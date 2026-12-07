import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, readFileSync, writeFileSync, readdirSync, rmSync, symlinkSync, statSync, realpathSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { execFileSync, spawnSync } from 'node:child_process';
import { parseArgv, CommandInputError } from '../src/argument-parser.mjs';
import { PUBLIC_COMMAND_IDS } from '../src/command-catalog.mjs';
import { runPdd } from '../src/pdd-cli.mjs';
import { renderCompletion } from '../src/completion.mjs';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const temp = t => { const p = mkdtempSync(join(tmpdir(), 'pdd-alpha-')); t.after(() => rmSync(p, { recursive: true, force: true })); return p; };
const capture = () => ({ text: '', write(value) { this.text += value; } });

// Wrong: deleting the adapter leaves private catalog/validator routes or unknown help succeeds.
test('ALPHA1: only local plans are admitted without Host disposition or forwarded arguments', () => {
  assert.deepEqual(PUBLIC_COMMAND_IDS, ['setup', 'init', 'status', 'check', 'lint', 'vector.export', 'prove', 'try', 'owner', 'jobs', 'mcp', 'update', 'doctor', 'codex', 'claude', 'agy', 'accounts', 'accounts.list', 'accounts.status', 'accounts.add', 'accounts.import', 'accounts.use', 'accounts.next', 'accounts.reset', 'accounts.codex', 'accounts.sync', 'accounts.auto', 'accounts.pause', 'accounts.unpause', 'accounts.share', 'accounts.accept', 'accounts.unshare', 'accounts.leave', 'accounts.remove', 'accounts.log', 'product.status', 'product.next', 'product.start', 'autopilot.start', 'autopilot.stop', 'autopilot.status', 'autopilot.tick', 'autopilot.cluster', 'autopilot.investigate', 'autopilot.eject', 'metrics', 'completion', 'help', 'version', 'version.detailed']);
  for (const argv of [[], ['--help'], ['-h'], ['help'], ['--version'], ['completion', 'bash'],
    ['completion', 'zsh'], ['doctor'], ['doctor', '--json'], ['autopilot', 'status'], ['metrics'], ['metrics', '--repo', 'a/b', '--repo', 'c/d', '--tz', 'UTC', '--day-start', '09:00', '--window', '24h', '--json'], ['jobs'], ['mcp'], ['setup'], ['setup', '--skills-dir', '/tmp/s'], ['init'], ['status'], ['status', '--files'], ['status', '--files', '--all'], ['status', '--changed', '--json'], ['status', '--changed', '--branch', '--check', '--json'], ['prompts/app.prompt.md'], ['.'], ['--stop', 'demo'], ['product'], ['product', '--help'], ['autopilot', '--help'], ['metrics', '--help']]) {
    const input = [...argv], plan = parseArgv(input);
    assert.equal(plan.hostArgv, undefined); assert.equal(plan.host, undefined); assert.deepEqual(input, argv);
  }
  // G1: people call the skills in their own chat; pdd starts no session and no named-workflow chat.
  for (const argv of [['interface', 'draft'], ['approve', 'prompts/foo.prompt.md'], ['approve', '--help'], ['help', 'approve'], ['files'], ['files', '--json'], ['help', 'files'], ['update', '--check'], ['session'], ['session','--agent','claude','Draft a prompt'], ['workflow','feature'], ['workflow','bug','--agent','claude'], ['workflow','small-change','Fix it'], ['workflow','list'], ['workflow','run','bug','1'],
    ['sim', 'demo'], ['simulate', 'demo'],
    ['graph'], ['graph', '--open'], ['graph', '--help'], ['help', 'graph'], ['autopilot', 'graph'],
    ['contracts'], ['contracts', 'sync'], ['contracts', '--help'], ['help', 'contracts'], ['product', 'contracts'], ['help', 'product', 'contracts'],
    ['setup', 'now'], ['setup', '--json'], ['doctor', 'extra'], ['run', 'start', 'issue'], ['verify'], ['runtime', 'discover'],
    ['replay'], ['call'], ['tests'], ['phone'], ['machine'], ['repo'], ['agents'], ['workbench'],
    ['unknown', '--help'], ['workflow', 'new', 'feature'], ['workflow', 'list', '--brief'],
    ['workflow', 'list', '--json', '--json'], ['workflow', 'list', 'extra'], ['completion', 'fish'],
    ['completion'], ['--version', 'extra'], ['--skill'], ['--skill', '--json'], ['help', 'runtime'], ['--help', 'extra'], ['\0']]) {
    assert.throws(() => parseArgv(argv), CommandInputError, JSON.stringify(argv));
  }
});

test('pdd update selects the requested release channel', async () => {
  const channels = [];
  const cliUpdate = { runCliUpdate({ main }) { channels.push(main); return 0; } };
  for (const options of [[], ['--main']]) {
    assert.equal(await runPdd(['update', ...options], { cliUpdate, stdout: capture(), stderr: capture() }), 0);
  }
  assert.deepEqual(channels, [false, true]);
});

// Wrong: source-only smoke passes while packed dependencies, bin mappings or bundled guidance fail in a clean consumer.
test('ALPHA4: the packed npm package ships the launcher, skills and docs, and no JavaScript CLI', t => {
  const sandbox = temp(t);
  const emptyConfig = join(sandbox, 'empty-user-npmrc'), globalConfig = join(sandbox, 'empty-global-npmrc');
  writeFileSync(emptyConfig, ''); writeFileSync(globalConfig, '');
  const env = { PATH: process.env.PATH, HOME: join(sandbox, 'home'), TMPDIR: sandbox,
    npm_config_cache: join(sandbox, 'cache'), npm_config_userconfig: emptyConfig, npm_config_globalconfig: globalConfig,
    npm_config_offline: 'true', npm_config_audit: 'false', npm_config_fund: 'false' };
  const pack = JSON.parse(execFileSync('npm', ['pack', '--dry-run', '--ignore-scripts', '--json'],
    { cwd: root, env, encoding: 'utf8', timeout: 30000 }))[0];
  const names = pack.files.map(f => f.path);
  for (const required of ['bin/launcher.mjs', 'bin/pdd.mjs', 'bin/pdd-codex.mjs', 'bin/pdd-claude.mjs', 'bin/pdd-agy.mjs',
    'skills/pdd/SKILL.md', 'skills/pdd/references/prompting.md', 'skills/pdd/references/stories.md', 'skills/pdd/references/verification.md']) assert.ok(names.includes(required), required);
  for (const file of readdirSync(join(root, 'skills'), { recursive: true }))
    if (file.startsWith('pdd/') && statSync(join(root, 'skills', file)).isFile()) assert.ok(names.includes(`skills/${file}`), file);
  // The native program does the work: no JavaScript CLI and no runtime dependency ships.
  assert.deepEqual(names.filter(name => name.startsWith('src/')), []);
  assert.equal(JSON.parse(readFileSync(join(root, 'package.json'), 'utf8')).dependencies, undefined);
  // Installed examples require these six runnable scenarios; no native tests, fixtures or other test assets ship.
  assert.deepEqual(names.filter(name => name.startsWith('test/')).sort(), [
    'test/runtime/fake-database.json', 'test/runtime/fake-decision.json', 'test/runtime/fake-factory.json',
    'test/runtime/fake-files.json', 'test/runtime/fake-hash.json', 'test/runtime/fake-service.json'
  ]);
  assert.equal(names.some(name => name.includes('host-adapter') || /^(?:ops|infra|ui|\.pdd)\//.test(name) || name.startsWith('prompts/cli/')), false);
});

test('Direct Prompt Interpreter and product accept named local launchers; product completion keeps the built-in agent choices', () => {
  for (const name of ['Codex (work5)', 'Claude (work3)', 'codex', 'claude', 'gemini']) {
    const plan=parseArgv(['--agent',name,'my-story']);
    assert.equal(plan.commandId,'try');assert.equal(plan.options['--agent'],name);assert.deepEqual(plan.operands,['my-story']);
    const filePlan=parseArgv(['prompts/app.prompt.md','--agent',name]);
    assert.equal(filePlan.commandId,'try');assert.equal(filePlan.options['--agent'],name);assert.deepEqual(filePlan.operands,['prompts/app.prompt.md']);
  }
  for (const args of [['--agent'],['--agent',''],['--agent','   '],['product','start','run-1','--agent'],['product','start','run-1','--agent',''],['product','start','run-1','--agent','   ']]) assert.throws(()=>parseArgv(args),CommandInputError);
  // 2901: --agent may name an agents.json entry; the agent owner refuses an unknown name, not the parser.
  for (const agent of ['codex','claude','gemini','agy','Codex (work5)','other']) assert.equal(parseArgv(['product','start','run-1','--agent',agent]).options['--agent'],agent);
  for (const shell of ['bash','zsh']) {
    const completion=renderCompletion(shell);
    assert.doesNotMatch(completion,/(?:try|sim|simulate):--agent\)/);
    assert.match(completion,/product:--agent\)/);
  }
});

test('autopilot tick routes issue option to runAutopilotCommand', async () => {
  const stdout = capture(), stderr = capture(); let received;
  const autopilot = { runAutopilotCommand: async input => { received = input; return { exitCode: 0, stdout: 'Tick completed for issue #17.\n', stderr: '' }; } };
  assert.equal(await runPdd(['autopilot', 'tick', '--issue', '17', '--dry-run'], { autopilot, cwd: '/chosen', packageRoot: '/bundle', stdout, stderr }), 0);
  assert.equal(received.subcommand, 'tick');
  assert.equal(received.flags['--issue'], '17');
  assert.equal(received.flags['--dry-run'], true);
  assert.equal(stdout.text, 'Tick completed for issue #17.\n');
  assert.throws(() => parseArgv(['autopilot', 'tick', '--mode', 'bogus']), CommandInputError);
});

test('3578 pdd lint --local enforces default-on structural errors without pdd.json and exits 0 once fixed', async t => {
  const repo = temp(t);
  const home = temp(t);
  const state = temp(t);
  mkdirSync(join(repo, 'prompts/trust'), { recursive: true });
  writeFileSync(
    join(repo, 'prompts/trust/access.prompt.md'),
    '# Access\n\nOwn `src/access.mjs`.\n\n## Dependencies\n\nNone.\n',
  );
  writeFileSync(
    join(repo, 'prompts/trust/service.prompt.md'),
    '---\nkind: native-only\nreason: Native SQLite adapter.\n---\n\n# Service\n\n## Dependencies\n\n- [missing](missing.prompt.md)\n',
  );
  execFileSync('git', ['init', '-q'], { cwd: repo });
  execFileSync('git', ['add', '.'], { cwd: repo });
  execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', 'commit', '-q', '-m', 'init'], { cwd: repo });

  const env = { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, HOME: home, PDD_STATE_DIR: state, PDD_RUNTIME_URL: 'invalid' };
  const errOut = capture(), errErr = capture();
  const failCode = await runPdd(['lint', '--local'], { cwd: repo, env, stdout: errOut, stderr: errErr });
  assert.equal(failCode, 1);
  assert.match(errErr.text, /Error:.*\[broken-dependency-link\].*missing\.prompt\.md/);

  writeFileSync(
    join(repo, 'prompts/trust/service.prompt.md'),
    '---\nkind: native-only\nreason: Native SQLite adapter.\n---\n\n# Service\n\n## Dependencies\n\n- [access](access.prompt.md)\n',
  );
  const okOut = capture(), okErr = capture();
  const okCode = await runPdd(['lint', '--local'], { cwd: repo, env, stdout: okOut, stderr: okErr });
  assert.equal(okCode, 0, okErr.text);
  assert.equal(okErr.text, '');
});

test('3537 CLI: pdd --help omits approve, pdd approve exits 2 cleanly, and leftover strict_approvals in pdd.json does not break lint or prove', t => {
  const bin = join(root, 'bin', 'pdd.mjs');
  const help = spawnSync(process.execPath, [bin, '--help'], { encoding: 'utf8', timeout: 10000 });
  assert.equal(help.status, 0, help.stderr);
  assert.equal(help.stderr, '');
  const helpWithoutPaths = help.stdout.split('\n').filter(line => !/^(?:Skill|Prompting guide): /.test(line)).join('\n');
  assert.doesNotMatch(helpWithoutPaths, /\bapprove\b/i);

  for (const args of [['approve', 'prompts/foo.prompt.md'], ['approve', '--help'], ['help', 'approve']]) {
    const res = spawnSync(process.execPath, [bin, ...args], { encoding: 'utf8', timeout: 10000 });
    assert.equal(res.status, 2, `${args.join(' ')}: ${res.stderr}`);
    assert.equal(res.stdout, '');
    assert.match(res.stderr, /pdd approve was removed.*chat or GitHub PR review/i);
  }

  // Real repo whose pdd.json still carries leftover "strict_approvals": true runs pdd lint --local and pdd prove cleanly.
  const repo = temp(t), home = temp(t), state = temp(t);
  mkdirSync(join(repo, 'prompts'), { recursive: true });
  mkdirSync(join(repo, 'src'), { recursive: true });
  mkdirSync(join(repo, 'test'), { recursive: true });
  writeFileSync(join(repo, 'pdd.json'), JSON.stringify({
    strict_approvals: true,
    verify: {
      test: 'node --test test/app.test.mjs',
      paths: [{ id: 'app', name: 'App', when: ['src/app.mjs'], run: 'node --test test/app.test.mjs' }],
    },
  }, null, 2) + '\n');
  writeFileSync(join(repo, 'prompts/app.prompt.md'), '# App\n\nOwn `src/app.mjs`. Export `greet()` returning `"ok"`.\n\n## Dependencies\n\nNone.\n');
  writeFileSync(join(repo, 'src/app.mjs'), '// Prompt: prompts/app.prompt.md\n\nexport const greet = () => "ok";\n');
  writeFileSync(join(repo, 'test/app.test.mjs'), 'import test from "node:test";\nimport assert from "node:assert/strict";\nimport { greet } from "../src/app.mjs";\ntest("greet", () => { assert.equal(greet(), "ok"); });\n');
  const gitEnv = { ...process.env, HOME: home, GIT_AUTHOR_NAME: 'Test', GIT_AUTHOR_EMAIL: 'test@example.com', GIT_COMMITTER_NAME: 'Test', GIT_COMMITTER_EMAIL: 'test@example.com' };
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo, env: gitEnv });
  execFileSync('git', ['add', '.'], { cwd: repo, env: gitEnv });
  execFileSync('git', ['commit', '-q', '-m', 'seed'], { cwd: repo, env: gitEnv });

  const env = { PDD_NATIVE_BIN_DIR: process.env.PDD_NATIVE_BIN_DIR, PATH: process.env.PATH, HOME: home, PDD_STATE_DIR: state };
  const lintRes = spawnSync(process.execPath, [bin, 'lint', '--local'], { cwd: repo, env, encoding: 'utf8', timeout: 15000 });
  assert.equal(lintRes.status, 0, `lint stderr: ${lintRes.stderr}\nstdout: ${lintRes.stdout}`);

  const proveRes = spawnSync(process.execPath, [bin, 'prove', '--base', 'main'], { cwd: repo, env, encoding: 'utf8', timeout: 20000 });
  assert.equal(proveRes.status, 0, `prove stderr: ${proveRes.stderr}\nstdout: ${proveRes.stdout}`);
  assert.match(proveRes.stdout, /^Proved\.$/m);
});

test('3751 CLI: rejects --model without --ai on pdd lint and rejects unknown --model on pdd test', async () => {
  for (const argv of [
    ['lint', '--model', 'gpt-5'],
    ['lint', '--local', '--model', 'gpt-5'],
    ['lint', '--remote', '--model', 'gpt-5'],
  ]) {
    const out = capture(), err = capture();
    const code = await runPdd(argv, { stdout: out, stderr: err });
    assert.equal(code, 2, `${argv.join(' ')} must exit 2`);
    assert.equal(out.text, '');
    assert.match(err.text, /--ai/);
  }
  const out = capture(), err = capture();
  assert.equal(await runPdd(['test', '--model', 'gpt-5'], { stdout: out, stderr: err }), 2);
  assert.equal(out.text, '');
  assert.match(err.text, /unknown option "--model"/);
});
