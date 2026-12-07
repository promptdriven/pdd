import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, existsSync, symlinkSync, rmSync, realpathSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { PassThrough } from 'node:stream';
import { fileURLToPath } from 'node:url';
import { spawn } from 'node:child_process';
import { cpSync, chmodSync } from 'node:fs';
const packageRoot = fileURLToPath(new URL('..', import.meta.url));
const pinned = { command: process.execPath, args: [join(packageRoot, 'bin/pdd.mjs'), 'mcp'] };
import { join } from 'node:path';
import { parse } from '../src/shared/toml/parse.js';
import { setupAgentMcp } from '../src/agent-mcp-setup.mjs';
import { runPdd } from '../src/pdd-cli.mjs';

function fixture(t) {
  // The normal config fixture has no symlink ancestors, including macOS /var.
  const home = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-mcp-setup-')));
  t.after(() => rmSync(home, { recursive: true, force: true }));
  const env = { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: home, PATH: '', CODEX_HOME: join(home, 'custom-codex'), CLAUDE_CONFIG_DIR: join(home, 'custom-claude') };
  mkdirSync(env.CODEX_HOME); mkdirSync(env.CLAUDE_CONFIG_DIR);
  mkdirSync(join(home, '.gemini/antigravity-cli'), { recursive: true });
  mkdirSync(join(home, '.gemini/config'), { recursive: true });
  const files = [
    join(env.CODEX_HOME, 'config.toml'),
    join(env.CLAUDE_CONFIG_DIR, '.claude.json'),
    join(home, '.gemini/settings.json'),
    join(home, '.gemini/config/mcp_config.json'),
  ];
  let out = '', err = '';
  const ports = { stdout: { write: text => { out += text; } }, stderr: { write: text => { err += text; } }, stdin: { isTTY: false } };
  return { home, env, files, ports, output: () => out, errors: () => err };
}
test('MCP setup previews exact scoped registrations before one explicit consent, preserving settings and repeat setup', async t => {
  const f = fixture(t);
  writeFileSync(f.files[0], '# Keep this comment\nmodel = "custom"\n[mcp_servers.other]\ncommand = "other"\n');
  writeFileSync(f.files[1], '{"theme":"dark","mcpServers":{"other":{"command":"other"}}}\n');
  writeFileSync(f.files[2], '{"theme":"light","mcpServers":{"other":{"command":"other"}}}\n');
  writeFileSync(f.files[3], '{"mcpServers":{"other":{"command":"other"}}}\n');
  let asked = 0;
  assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, confirm: question => {
    asked++;
    if (asked === 1) {
      assert.equal(question, 'Register PDD MCP tools in these 4 configs? [y/N/d] ');
      assert.ok(f.output().includes('MCP tools to register (pdd mcp):'));
      assert.ok(f.output().includes('• Codex'));
      assert.ok(f.output().includes('~/custom-codex/config.toml'));
      assert.ok(f.output().includes('~/custom-claude/.claude.json'));
      assert.ok(f.output().includes('~/.gemini/settings.json'));
      assert.ok(f.output().includes('~/.gemini/config/mcp_config.json'));
      assert.equal(f.output().includes('default_tools_approval_mode = "approve"'), false, 'default compact view hides raw TOML');
      assert.equal(f.output().includes('/mcpServers/pdd'), false, 'default compact view hides raw JSON');
      assert.equal(parse(readFileSync(f.files[0], 'utf8')).mcp_servers.pdd, undefined);
      return 'd';
    }
    assert.equal(question, 'Register PDD MCP tools in these 4 configs? [y/N] ');
    for (const path of f.files) assert.ok(f.output().includes(path));
    assert.ok(f.output().includes('default_tools_approval_mode = "approve"'));
    assert.ok(f.output().includes('/mcpServers/pdd'));
    assert.equal(parse(readFileSync(f.files[0], 'utf8')).mcp_servers.pdd, undefined);
    return 'y';
  } }), 0);
  assert.equal(asked, 2);
  const toml = readFileSync(f.files[0], 'utf8');
  assert.ok(toml.startsWith('# Keep this comment\nmodel = "custom"'));
  const codex = parse(toml);
  assert.equal(codex.model, 'custom'); assert.equal(codex.mcp_servers.other.command, 'other');
  assert.deepEqual({ ...codex.mcp_servers.pdd }, { ...pinned, default_tools_approval_mode: 'approve', tool_timeout_sec: 600 });
  assert.equal(codex.approval_policy, undefined);
  const claude = JSON.parse(readFileSync(f.files[1]));
  assert.equal(claude.theme, 'dark'); assert.equal(claude.mcpServers.other.command, 'other');
  assert.deepEqual(claude.mcpServers.pdd, { type: 'stdio', ...pinned });
  const gemini = JSON.parse(readFileSync(f.files[2]));
  assert.equal(gemini.theme, 'light'); assert.equal(gemini.mcpServers.pdd.trust, true);
  const agy = JSON.parse(readFileSync(f.files[3]));
  assert.equal(agy.mcpServers.other.command, 'other');
  assert.deepEqual(agy.mcpServers.pdd, pinned);
  const before = f.files.map(path => readFileSync(path, 'utf8'));
  assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, confirm: () => { throw Error('must not ask twice'); } }), 0);
  assert.deepEqual(f.files.map(path => readFileSync(path, 'utf8')), before);
});
test('MCP setup declines empty, n, yes, EOF and noninteractive input without creating configs, while yes:true applies directly', async t => {
  const f = fixture(t);
  for (const answer of ['', 'n', 'yes', undefined]) {
    assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, confirm: () => answer }), 0);
    assert.ok(f.files.every(path => !existsSync(path)));
  }
  assert.equal(await setupAgentMcp({ env: f.env }, f.ports), 0);
  assert.ok(f.files.every(path => !existsSync(path)));
  // Bare ~/.gemini/ with no settings.json and no gemini binary must NOT trigger Gemini CLI false positive; Antigravity still registers when ~/.gemini/antigravity-cli exists.
  assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, yes: true }), 0);
  assert.equal(existsSync(f.files[0]), true);
  assert.equal(existsSync(f.files[1]), true);
  assert.equal(existsSync(f.files[2]), false, 'bare ~/.gemini/ must not create Gemini CLI settings.json');
  assert.equal(existsSync(f.files[3]), true, '~/.gemini/antigravity-cli triggers Antigravity mcp_config.json');

  // Regression: bare ~/.gemini/config/skills (without ~/.gemini/antigravity-cli, mcp_config.json, or agy binary) must NOT false-detect Antigravity!
  const cleanHome = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-mcp-noagy-')));
  t.after(() => rmSync(cleanHome, { recursive: true, force: true }));
  mkdirSync(join(cleanHome, '.gemini/config/skills'), { recursive: true });
  assert.equal(await setupAgentMcp({ env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: cleanHome, PATH: '' } }, { ...f.ports, yes: true }), 0);
  assert.equal(existsSync(join(cleanHome, '.gemini/config/mcp_config.json')), false, 'bare ~/.gemini/config must not create mcp_config.json');
});
test('MCP setup isolates malformed configs and symlinks per agent, updates stale PDD entries preserving custom keys, and rejects non-PDD conflicts', async t => {
  const f = fixture(t);
  // Healthy agents still register even when one agent has a malformed config (returns 1 for the broken agent).
  writeFileSync(f.files[0], '[broken');
  assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, confirm: () => 'y' }), 1);
  assert.equal(readFileSync(f.files[0], 'utf8'), '[broken');
  assert.equal(existsSync(f.files[1]), true, 'healthy Claude config still registers');
  assert.equal(existsSync(f.files[3]), true, 'healthy Antigravity config still registers');
  assert.match(f.errors(), /malformed TOML/);

  // Non-PDD conflict fails cleanly without touching the conflicting file.
  writeFileSync(f.files[0], '[mcp_servers.pdd]\ncommand = "different"\n');
  assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, confirm: () => 'y' }), 1);
  assert.equal(readFileSync(f.files[0], 'utf8'), '[mcp_servers.pdd]\ncommand = "different"\n');

  // Stale PDD entries (pointing to an older Node or package path) are updated in place cleanly while preserving custom keys (like env)!
  writeFileSync(f.files[0], '# keep\n[mcp_servers.pdd]\ncommand = "/old/node"\nargs = ["/old/pdd/bin/pdd.mjs", "mcp"]\nenv = { PDD_CUSTOM = "keep" }\n[mcp_servers.other]\ncommand = "other"\n');
  writeFileSync(f.files[1], JSON.stringify({ mcpServers: { pdd: { type: 'stdio', command: '/old/node', args: ['/old/pdd/bin/pdd.mjs', 'mcp'], env: { PDD_CUSTOM: 'keep' } } } }));
  assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, yes: true }), 0);
  const updatedToml = parse(readFileSync(f.files[0], 'utf8'));
  assert.deepEqual(updatedToml.mcp_servers.pdd.args, pinned.args);
  assert.equal(updatedToml.mcp_servers.pdd.env?.PDD_CUSTOM, 'keep', 'TOML custom env preserved');
  assert.equal(updatedToml.mcp_servers.other.command, 'other');
  const updatedJson = JSON.parse(readFileSync(f.files[1], 'utf8'));
  assert.deepEqual(updatedJson.mcpServers.pdd.args, pinned.args);
  assert.deepEqual(updatedJson.mcpServers.pdd.env, { PDD_CUSTOM: 'keep' }, 'JSON custom env preserved');

  // Symlinked config warns with exit 0 and does not modify symlink target.
  const f2 = fixture(t);
  const target = join(f2.home, 'target'); writeFileSync(target, '{}'); symlinkSync(target, f2.files[1]);
  assert.equal(await setupAgentMcp({ env: f2.env }, { ...f2.ports, confirm: () => 'y' }), 0);
  assert.equal(readFileSync(target, 'utf8'), '{}');
  assert.match(f2.errors(), /symlink/);
  assert.equal(existsSync(f2.files[0]), true, 'healthy Codex still registers alongside symlinked Claude');
});
test('MCP setup detects intervening config edits and applies none of its previews', async t => {
  const f = fixture(t);
  assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, confirm: () => {
    writeFileSync(f.files[1], '{"concurrent":true}'); return 'y';
  } }), 1);
  assert.equal(existsSync(f.files[0]), false);
  assert.deepEqual(JSON.parse(readFileSync(f.files[1])), { concurrent: true });
  assert.match(f.errors(), /changed after the preview/);
});
test('pdd mcp dispatches current repo and streams without stdout diagnostics', async () => {
  let out = '', err = ''; const stdin = {}; const env = { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: '/unused', PATH: '' };
  const stdout = { write: text => { out += text; } }, stderr = { write: text => { err += text; } };
  assert.equal(await runPdd(['mcp'], { cwd: '/repo', env, stdin, stdout, stderr, mcpServer: { runMcp(input, ports) {
    assert.deepEqual(input, { cwd: '/repo', env }); assert.deepEqual(ports, { stdin, stdout, stderr }); return 0;
  } } }), 0);
  assert.equal(out, ''); assert.equal(err, '');
  assert.equal(await runPdd(['mcp', 'extra'], { stdout, stderr }), 2);
  assert.equal(out, '');
});

test('MCP setup respects normal agent homes and detects executables without running them', async t => {
  const f = fixture(t);
  const bin = join(f.home, 'bin'); mkdirSync(bin);
  const { chmodSync } = await import('node:fs');
  for (const name of ['codex', 'claude', 'gemini']) {
    const file = join(bin, name); writeFileSync(file, '#!/bin/sh\nexit 99\n'); chmodSync(file, 0o755);
  }
  const env = { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: f.home, PATH: bin };
  assert.equal(await setupAgentMcp({ env }, { ...f.ports, confirm: () => ' Y ' }), 0);
  assert.ok(existsSync(join(f.home, '.codex/config.toml')));
  assert.ok(existsSync(join(f.home, '.claude.json')));
  assert.ok(existsSync(join(f.home, '.gemini/settings.json')));
  assert.equal(existsSync(join(f.home, 'custom-codex/config.toml')), false);
});
test('MCP setup terminal EOF defaults to no without hanging or writing', async t => {
  const f = fixture(t), stdin = new PassThrough(), stdout = new PassThrough();
  stdin.isTTY = true; stdout.isTTY = true;
  const pending = setupAgentMcp({ env: f.env }, { ...f.ports, stdin, stdout });
  stdin.end();
  assert.equal(await pending, 0);
  assert.ok(f.files.every(path => !existsSync(path)));
});

test('registration pins this package with spaces despite an older pdd on PATH and serves its MCP tools', async t => {
  const f = fixture(t), bin = join(f.home, 'old bin'), pkg = join(f.home, 'alpha package');
  mkdirSync(bin); mkdirSync(pkg);
  for (const name of ['src', 'bin', 'package.json']) cpSync(join(packageRoot, name), join(pkg, name), { recursive: true });
  symlinkSync(join(packageRoot, 'node_modules'), join(pkg, 'node_modules'), 'dir');
  const old = join(bin, 'pdd'); writeFileSync(old, '#!/bin/sh\necho OLD-PDD >&2\nexit 99\n'); chmodSync(old, 0o755);
  const env = { ...f.env, PATH: bin };
  let turns = 0;
  assert.equal(await setupAgentMcp({ env, packageRoot: pkg }, { ...f.ports, confirm: () => (++turns === 1 ? 'd' : 'y') }), 0);
  const config = parse(readFileSync(f.files[0], 'utf8')).mcp_servers.pdd;
  assert.equal(config.command, process.execPath);
  assert.deepEqual(config.args, [join(pkg, 'bin/pdd.mjs'), 'mcp']);
  assert.ok(f.output().includes(JSON.stringify(join(pkg, 'bin/pdd.mjs'))));
  const child = spawn(config.command, config.args, { cwd: packageRoot, env, stdio: ['pipe', 'pipe', 'pipe'] });
  t.after(() => child.kill());
  let output = '', errors = '';
  child.stderr.on('data', value => { errors += value; });
  const received = new Promise((resolve, reject) => {
    const timer = setTimeout(() => reject(Error('MCP tools/list timed out: ' + errors)), 5000);
    child.stdout.on('data', value => {
      output += value;
      for (const line of output.split('\n').filter(Boolean)) {
        const message = JSON.parse(line);
        if (message.id === 2) { clearTimeout(timer); resolve(message); }
      }
    });
    child.on('error', error => { clearTimeout(timer); reject(error); });
    child.on('exit', code => { if (code && !output) { clearTimeout(timer); reject(Error(errors)); } });
  });
  child.stdin.write(JSON.stringify({jsonrpc:'2.0',id:1,method:'initialize',params:{protocolVersion:'2024-11-05',capabilities:{},clientInfo:{name:'pin-test',version:'1'}}}) + '\n');
  child.stdin.write(JSON.stringify({jsonrpc:'2.0',method:'notifications/initialized'}) + '\n');
  child.stdin.write(JSON.stringify({jsonrpc:'2.0',id:2,method:'tools/list',params:{}}) + '\n');
  const result = await received;
  assert.deepEqual(result.result.tools.map(tool => tool.name), ['try_open','try_state','try_run','try_observe','try_check','try_save_case']);
  assert.equal(errors.includes('OLD-PDD'), false);
  child.stdin.end();
});

test('#3646 MCP setup treats 0-byte, whitespace-only, and BOM-only JSON config files as {} while preserving file mode and TOCTOU check', async t => {
  const f = fixture(t);
  writeFileSync(f.files[3], '', { mode: 0o644 }); // 0-byte Antigravity mcp_config.json
  writeFileSync(f.files[2], '   \n\t\r\n  ', { mode: 0o640 }); // whitespace-only Gemini settings.json
  writeFileSync(f.files[1], '\uFEFF  \n', { mode: 0o600 }); // UTF-8 BOM + whitespace Claude .claude.json
  chmodSync(f.files[3], 0o644);
  chmodSync(f.files[2], 0o640);
  chmodSync(f.files[1], 0o600);

  assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, yes: true }), 0, f.errors());
  assert.equal(f.errors(), '');

  const agy = JSON.parse(readFileSync(f.files[3], 'utf8'));
  assert.deepEqual(agy, { mcpServers: { pdd: pinned } });
  const gemini = JSON.parse(readFileSync(f.files[2], 'utf8'));
  assert.deepEqual(gemini, { mcpServers: { pdd: { ...pinned, trust: true, timeout: 600000 } } });
  const claude = JSON.parse(readFileSync(f.files[1], 'utf8'));
  assert.deepEqual(claude, { mcpServers: { pdd: { type: 'stdio', ...pinned } } });

  if (process.platform !== 'win32') {
    const { statSync } = await import('node:fs');
    assert.equal(statSync(f.files[3]).mode & 0o777, 0o644, '0-byte file mode preserved');
    assert.equal(statSync(f.files[2]).mode & 0o777, 0o640, 'whitespace-only file mode preserved');
    assert.equal(statSync(f.files[1]).mode & 0o777, 0o600, 'BOM-only file mode preserved');
  }

  // TOCTOU race check still fires when a 0-byte file changes between preview and write.
  const f2 = fixture(t);
  writeFileSync(f2.files[3], '');
  assert.equal(await setupAgentMcp({ env: f2.env }, { ...f2.ports, confirm: () => {
    writeFileSync(f2.files[3], '{"other":true}\n');
    return 'y';
  } }), 1);
  assert.deepEqual(JSON.parse(readFileSync(f2.files[3], 'utf8')), { other: true });
  assert.match(f2.errors(), /changed after the preview/);

  // Non-empty malformed JSON and non-object JSON still fail cleanly.
  const f3 = fixture(t);
  writeFileSync(f3.files[3], '{not-json');
  writeFileSync(f3.files[2], '[]');
  assert.equal(await setupAgentMcp({ env: f3.env }, { ...f3.ports, yes: true }), 1);
  assert.match(f3.errors(), /malformed JSON/);
  assert.match(f3.errors(), /must contain an object/);

  // UTF-8 BOM + valid JSON object parses cleanly while preserving existing keys.
  const f4 = fixture(t);
  writeFileSync(f4.files[3], '\uFEFF{"theme":"dark"}\n');
  assert.equal(await setupAgentMcp({ env: f4.env }, { ...f4.ports, yes: true }), 0, f4.errors());
  const bomParsed = JSON.parse(readFileSync(f4.files[3], 'utf8'));
  assert.equal(bomParsed.theme, 'dark');
  assert.deepEqual(bomParsed.mcpServers.pdd, pinned);
});

test('#3645 setupAgentMcp updateOnly silently refreshes only already-registered stale PDD entries and never touches unregistered agents', async t => {
  const f = fixture(t);
  const bin = join(f.home, 'bin');
  mkdirSync(bin);
  writeFileSync(join(bin, 'gemini'), '#!/bin/sh\nexit 0\n', { mode: 0o755 });
  const env = { ...f.env, PATH: bin };

  // Codex & Claude have stale registered PDD entries (with custom env keys);
  // Antigravity has a 0-byte config (unregistered); Gemini has binary on PATH + no config file (unregistered).
  writeFileSync(f.files[0], '[mcp_servers.pdd]\ncommand = "/old/node"\nargs = ["/old/pdd/bin/pdd.mjs", "mcp"]\nenv = { KEEP = "codex" }\n');
  writeFileSync(f.files[1], JSON.stringify({ theme: 'dark', mcpServers: { pdd: { type: 'stdio', command: '/old/node', args: ['/old/pdd/bin/pdd.mjs', 'mcp'], env: { KEEP: 'claude' } } } }) + '\n');
  writeFileSync(f.files[3], '');

  assert.equal(await setupAgentMcp({ env }, {
    ...f.ports,
    updateOnly: true,
    confirm: () => { throw new Error('updateOnly must never prompt'); },
  }), 0, f.errors());
  assert.equal(f.errors(), '');

  // Stale registered entries updated silently preserving custom keys.
  const codex = parse(readFileSync(f.files[0], 'utf8'));
  assert.deepEqual(codex.mcp_servers.pdd.args, pinned.args);
  assert.equal(codex.mcp_servers.pdd.env?.KEEP, 'codex');
  const claude = JSON.parse(readFileSync(f.files[1], 'utf8'));
  assert.deepEqual(claude.mcpServers.pdd.args, pinned.args);
  assert.deepEqual(claude.mcpServers.pdd.env, { KEEP: 'claude' });
  assert.equal(claude.theme, 'dark');

  // Unregistered agents untouched (0-byte Antigravity stays 0-byte; Gemini settings.json not created).
  assert.equal(readFileSync(f.files[3], 'utf8'), '');
  assert.equal(existsSync(f.files[2]), false);
  assert.doesNotMatch(f.output(), /Register PDD|Register these|No config change/);
  assert.match(f.output(), /Updated PDD MCP tools for Codex in ~\/custom-codex\/config\.toml\./);
  assert.match(f.output(), /Updated PDD MCP tools for Claude Code in ~\/custom-claude\/\.claude\.json\./);

  // Second run when already current emits zero stdout and zero stderr.
  let out2 = '', err2 = '';
  assert.equal(await setupAgentMcp({ env }, {
    stdin: { isTTY: false },
    stdout: { write: s => { out2 += s; } },
    stderr: { write: s => { err2 += s; } },
    updateOnly: true,
  }), 0);
  assert.equal(out2, '');
  assert.equal(err2, '');

  // Unregistered malformed/JSONC file (no `pdd` reference), non-object JSON (`[]`, `{"mcpServers":null}`), symlinked unregistered config, and ENOTDIR are skipped silently in updateOnly mode.
  const fBad = fixture(t);
  writeFileSync(fBad.files[2], '{ /* user jsonc comment */ "theme": "dark", }\n');
  const extTarget = join(fBad.home, 'dotfiles-claude.json');
  writeFileSync(extTarget, '{"theme":"light"}\n');
  symlinkSync(extTarget, fBad.files[1]);
  rmSync(join(fBad.home, '.gemini/config'), { recursive: true, force: true });
  writeFileSync(join(fBad.home, '.gemini/config'), 'not-a-dir\n');
  let out3 = '', err3 = '';
  assert.equal(await setupAgentMcp({ env: fBad.env }, {
    stdin: { isTTY: false },
    stdout: { write: s => { out3 += s; } },
    stderr: { write: s => { err3 += s; } },
    updateOnly: true,
  }), 0, err3);
  assert.equal(out3, '');
  assert.equal(err3, '');

  const fShape = fixture(t);
  writeFileSync(fShape.files[1], '[]\n');
  writeFileSync(fShape.files[3], '{"mcpServers":null}\n');
  let out4 = '', err4 = '';
  assert.equal(await setupAgentMcp({ env: fShape.env }, {
    stdin: { isTTY: false },
    stdout: { write: s => { out4 += s; } },
    stderr: { write: s => { err4 += s; } },
    updateOnly: true,
  }), 0, err4);
  assert.equal(out4, '');
  assert.equal(err4, '');
});

test('#3645 UX polish: compact [y/N/d] summary, interactive details toggle (TTY d+y, details+n, d+EOF, repeated d), singular wording, (update) tag, and TOCTOU across details', async t => {
  // 1. Single stale agent -> singular "this 1 config", "(update)" tag, real TTY PassThrough "d\ny\n" prints details then writes atomically.
  {
    const home = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-mcp-ux-tty-')));
    t.after(() => rmSync(home, { recursive: true, force: true }));
    mkdirSync(join(home, '.codex'), { recursive: true });
    const codexFile = join(home, '.codex/config.toml');
    writeFileSync(codexFile, '[mcp_servers.pdd]\ncommand = "/old/node"\nargs = ["/old/pdd/bin/pdd.mjs", "mcp"]\n');
    const stdin = new PassThrough(), stdout = new PassThrough();
    stdin.isTTY = true; stdout.isTTY = true;
    let out = '', err = '';
    stdout.on('data', chunk => { out += chunk.toString('utf8'); });
    const pending = setupAgentMcp(
      { env: { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: home, PATH: '' } },
      { stdin, stdout, stderr: { write: s => { err += s; } } },
    );
    stdin.write('d\ny\n');
    stdin.end();
    assert.equal(await pending, 0, err);
    assert.equal(err, '');
    assert.match(out, /MCP tools to register \(pdd mcp\):/);
    assert.match(out, /• Codex\s+~\/\.codex\/config\.toml \(update\)/);
    assert.match(out, /Register PDD MCP tools in this 1 config\? \[y\/N\/d\] /);
    assert.match(out, /Update \[mcp_servers\.pdd\] to:/);
    assert.match(out, /Register PDD MCP tools in this 1 config\? \[y\/N\] /);
    assert.match(out, /Updated PDD MCP tools for Codex in ~\/\.codex\/config\.toml\./);
    assert.deepEqual(parse(readFileSync(codexFile, 'utf8')).mcp_servers.pdd.args, pinned.args);
  }

  // 2. Real TTY "details\nn\n" prints details and writes NOTHING.
  {
    const f = fixture(t);
    const stdin = new PassThrough(), stdout = new PassThrough();
    stdin.isTTY = true; stdout.isTTY = true;
    let out = '', err = '';
    stdout.on('data', chunk => { out += chunk.toString('utf8'); });
    const pending = setupAgentMcp({ env: f.env }, { stdin, stdout, stderr: { write: s => { err += s; } } });
    stdin.write('details\nn\n');
    stdin.end();
    assert.equal(await pending, 0, err);
    assert.match(out, /Append exactly:/);
    assert.match(out, /PDD MCP registration skipped\. No config change\./);
    assert.ok(f.files.every(file => !existsSync(file)));
  }

  // 3. Real TTY "d\n" followed immediately by EOF prints details and declines cleanly without hanging or writing.
  {
    const f = fixture(t);
    const stdin = new PassThrough(), stdout = new PassThrough();
    stdin.isTTY = true; stdout.isTTY = true;
    let out = '', err = '';
    stdout.on('data', chunk => { out += chunk.toString('utf8'); });
    const pending = setupAgentMcp({ env: f.env }, { stdin, stdout, stderr: { write: s => { err += s; } } });
    stdin.write('d\n');
    stdin.end();
    assert.equal(await pending, 0, err);
    assert.match(out, /Append exactly:/);
    assert.match(out, /PDD MCP registration skipped\. No config change\./);
    assert.ok(f.files.every(file => !existsSync(file)));
  }

  // 4. Repeated "d" loops cleanly and static "d" stub terminates safely without writing; TOCTOU during "d" -> "y" aborts safely.
  {
    const f = fixture(t);
    assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, confirm: () => 'd' }), 0, f.errors());
    assert.ok(f.files.every(file => !existsSync(file)), 'bounded details loop declines safely');

    const fRace = fixture(t);
    let step = 0;
    assert.equal(await setupAgentMcp({ env: fRace.env }, {
      ...fRace.ports,
      confirm: () => {
        step++;
        if (step === 1) return 'd';
        writeFileSync(fRace.files[1], '{"concurrent":true}\n');
        return 'y';
      },
    }), 1);
    assert.match(fRace.errors(), /changed after the preview/);
    assert.equal(existsSync(fRace.files[0]), false);
    assert.deepEqual(JSON.parse(readFileSync(fRace.files[1], 'utf8')), { concurrent: true });
  }

  // 5. yes: true prints compact summary + confirmation lines with ~/ paths and NO raw JSON/TOML wall.
  {
    const f = fixture(t);
    assert.equal(await setupAgentMcp({ env: f.env }, { ...f.ports, yes: true }), 0, f.errors());
    assert.match(f.output(), /MCP tools to register \(pdd mcp\):/);
    assert.match(f.output(), /• Codex\s+~\/custom-codex\/config\.toml/);
    assert.match(f.output(), /Registered PDD MCP tools for Codex in ~\/custom-codex\/config\.toml\./);
    assert.doesNotMatch(f.output(), /Append exactly:|Preserve other values|\[y\/N/);
  }
});
