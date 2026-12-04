import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { PUBLIC_COMMAND_MANIFEST, PUBLIC_COMMAND_ROUTES, PUBLIC_HELP_TEXT } from '../src/command-catalog.mjs';
import { renderHelp, runPdd } from '../src/pdd-cli.mjs';
import { STATE_EXIT_CODES } from '../src/runtime-exit.mjs';

const sink = () => ({ text: '', write(chunk) { this.text += chunk; return true; } });
const ANSI_RE = /\x1b\[[0-9;]*[A-Za-z]/;

async function runHelp(argv, packageRoot = '/opt/pdd') {
  const stdout = sink(), stderr = sink();
  const exit = await runPdd(argv, { stdout, stderr, packageRoot, cwd: '/nonexistent/dir' });
  return { exit, stdout: stdout.text, stderr: stderr.text };
}

test('root help aligns the update description with the neighboring commands', async () => {
  const { stdout } = await runHelp(['--help']);
  const lines = stdout.split('\n');
  const [update, ...neighbors] = [
    '  pdd update [--main]',
    '  pdd owner <file...>',
    '  pdd prove [--base REF]',
    '  pdd vector export [INPUT]',
  ].map(command => {
    const line = lines.find(row => row.startsWith(command));
    assert.ok(line, command);
    return line.length - line.slice(command.length).trimStart().length;
  });
  assert.deepEqual(neighbors, [update, update, update]);
});

test('3496: root help is concise, grouped human-first, chronological, 80-column wrapped, and identical across aliases', async () => {
  const aliases = [[], ['--help'], ['-h'], ['-help'], ['help'], ['help', '--help'], ['help', '-h']];
  const results = await Promise.all(aliases.map(argv => runHelp(argv)));
  const baseline = results[0].stdout;

  for (let i = 0; i < aliases.length; i++) {
    assert.equal(results[i].exit, 0, JSON.stringify(aliases[i]));
    assert.equal(results[i].stderr, '', JSON.stringify(aliases[i]));
    assert.equal(results[i].stdout, baseline, JSON.stringify(aliases[i]));
    assert.doesNotMatch(results[i].stdout, ANSI_RE);
  }

  // Concise scannable entry point rather than multi-page wall of option paragraphs
  assert.ok(Buffer.byteLength(baseline, 'utf8') < 4500, `expected concise root help, got ${Buffer.byteLength(baseline, 'utf8')} bytes`);
  const allLines = baseline.replace(/\n$/, '').split('\n');
  assert.ok(allLines.length <= 55, `expected <= 55 lines in root help, got ${allLines.length}`);

  // Leads with description, usage, and concise numbered Quick start
  assert.equal(allLines[0], 'PDD: prompt-driven development for your coding agent.');
  assert.equal(allLines[2], 'Usage: pdd <PROMPT.md|STORY|.> [args...]  |  pdd <command> [options]');
  assert.equal(allLines[4], 'Quick start:');
  assert.match(baseline, /Quick start:\n  1\. pdd setup\b[\s\S]*?\n  2\. pdd doctor\b[\s\S]*?\n  3\. pdd init\b[\s\S]*?\n  4\. \/pdd <task>/);
  assert.doesNotMatch(baseline, /\b(?:sim|simulate|simulator)\b/i, 'root help has zero sim/simulate/Simulator wording');

  // Human-first group ordering: Core PDD workflow before Product, Autopilot, Cloud accounts, Help
  const coreIdx = baseline.indexOf('Core PDD workflow:');
  const productIdx = baseline.indexOf('Product (pdd product --help):');
  const autopilotIdx = baseline.indexOf('Autopilot (pdd autopilot --help):');
  const accountsIdx = baseline.indexOf('Cloud accounts (pdd accounts --help):');
  const helpIdx = baseline.indexOf('Help:');
  assert.ok(coreIdx > 0 && coreIdx < productIdx, 'Core PDD workflow comes before Product');
  assert.ok(productIdx < autopilotIdx, 'Product comes before Autopilot');
  assert.ok(autopilotIdx < accountsIdx, 'Autopilot comes before Cloud accounts');
  assert.ok(accountsIdx < helpIdx, 'Cloud accounts comes before Help');

  // Chronological Core PDD workflow order: status -> owner -> lint -> lint --ai (recommended) -> test -> direct run -> prove -> update
  const coreBlock = baseline.slice(coreIdx, productIdx);
  const orderedCore = [
    '  pdd status [--files|--changed]',
    '  pdd owner <file...>',
    '  pdd lint [TARGET...] [--diff]',
    '  pdd lint --ai [--diff]',
    '  pdd test [STORY...]',
    '  pdd <PROMPT.md|STORY|.>',
    '  pdd prove [--base REF]',
    '  pdd vector export [INPUT]',
    '  pdd update [--main]',
  ];
  let prev = -1;
  for (const needle of orderedCore) {
    const pos = coreBlock.indexOf(needle);
    assert.ok(pos > prev, `expected "${needle}" in chronological order inside Core PDD workflow`);
    prev = pos;
  }
  assert.match(coreBlock, /pdd lint --ai .*recommended/);

  // Removed and plumbing commands stay out of everyday root help
  assert.doesNotMatch(baseline, /\bpdd (?:graph|contracts|files)\b/);
  assert.doesNotMatch(baseline, /\bpdd (?:mcp|jobs|completion)\b/);
  assert.doesNotMatch(baseline, /Feature Map/);
  assert.doesNotMatch(baseline, /skills\/pdd\/SKILL\.md/);

  // Core commands come right at the top
  assert.ok(baseline.indexOf('  pdd autopilot status') > autopilotIdx);
  assert.ok(baseline.includes('  pdd --version                  Show CLI version.'));
  assert.ok(baseline.includes('  pdd help all                   Show all commands, including advanced tools.'));

  // No removed approve command or duplicate approval heredoc blocks on root help
  assert.doesNotMatch(baseline, /\bapprove\b/i);
  assert.doesNotMatch(baseline, /<<'PDD_SAID'/);

  // Every single line of root `pdd --help` fits in <= 80 columns
  for (const line of allLines) {
    assert.ok(line.length <= 80, `root help line exceeds 80 columns (${line.length}): "${line}"`);
  }
  for (const line of PUBLIC_HELP_TEXT.promptingLines) {
    assert.ok(line.length <= 80, `promptingLine exceeds 80 columns (${line.length}): "${line}"`);
  }

  // Concise single-line footer points to focused command help; `pdd help all` reveals hidden plumbing tools
  assert.match(baseline, /Run pdd <command> --help for options/);
  const allRes = await runHelp(['help', 'all']);
  const dashAllRes = await runHelp(['--help', '--all']);
  assert.equal(allRes.exit, 0);
  assert.equal(allRes.stderr, '');
  assert.equal(allRes.stdout, dashAllRes.stdout);
  for (const hiddenCmd of ['pdd vector export', 'pdd mcp', 'pdd jobs', 'pdd completion bash|zsh', 'pdd -VV']) {
    assert.ok(allRes.stdout.includes(hiddenCmd), `pdd help all includes ${hiddenCmd}`);
  }
  for (const line of allRes.stdout.split('\n')) {
    assert.ok(line.length <= 80, `pdd help all line exceeds 80 columns (${line.length}): "${line}"`);
  }
});

test('3496: focused family and command help exposes clean everyday help and complete --help --all options within 80 columns', async () => {
  const conciseFamilies = new Set(['test', 'prove', '.', 'setup', 'init', 'doctor', 'update']);
  const families = ['status', 'owner', 'test', 'lint', 'prove', '.', 'setup', 'init', 'doctor', 'update', 'accounts', 'product', 'autopilot', 'metrics'];
  for (const family of families) {
    const res = await runHelp([family, '--help']);
    assert.equal(res.exit, 0, `${family} --help`);
    assert.equal(res.stderr, '', `${family} --help`);
    assert.doesNotMatch(res.stdout, /\b(?:sim|simulate|simulator)\b/i, `${family} --help has zero sim/simulate/Simulator wording`);
    for (const renderedLine of res.stdout.split('\n')) {
      assert.ok(renderedLine.length <= 80, `${family} --help line exceeds 80 columns (${renderedLine.length}): "${renderedLine}"`);
    }

    const fullRes = conciseFamilies.has(family) ? await runHelp([family, '--help', '--all']) : res;
    assert.equal(fullRes.exit, 0, `${family} --help --all`);
    assert.equal(fullRes.stderr, '', `${family} --help --all`);
    const unwrapped = fullRes.stdout.replace(/\|\n      /g, '|').replace(/\n      /g, ' ');
    const expectedForms = family === '.'
      ? PUBLIC_COMMAND_ROUTES.find(r => r.id === 'try').forms
      : PUBLIC_COMMAND_MANIFEST.filter(({ form }) => form.slice(4).split(/\s+/)[0] === family);
    assert.ok(expectedForms.length > 0, `manifest has forms for ${family}`);
    for (const entry of expectedForms) {
      assert.ok(unwrapped.includes(`  ${entry.form}\n`), `${family} --help --all includes ${entry.form}`);
    }
    for (const renderedLine of fullRes.stdout.split('\n')) {
      assert.ok(renderedLine.length <= 80, `${family} --help --all line exceeds 80 columns (${renderedLine.length}): "${renderedLine}"`);
    }
  }

  // Everyday `pdd test --help` stays within 30 lines and 79 cols; `pdd . --help` stays concise
  const testHelpLines = (await runHelp(['test', '--help'])).stdout.replace(/\n$/, '').split('\n');
  assert.ok(testHelpLines.length <= 30, `expected <= 30 lines in pdd test --help, got ${testHelpLines.length}`);
  for (const line of testHelpLines) assert.ok(line.length <= 79, `test --help exceeds 79 cols (${line.length}): ${line}`);
  for (const state of ['unknown', 'refused', 'not run']) {
    const code = STATE_EXIT_CODES[state];
    const row = testHelpLines.find(line => line.trimStart().startsWith(`${code} `));
    assert.ok(row?.toLowerCase().includes(state), `exit ${code} should describe ${state}`);
  }
  const dotHelpLines = (await runHelp(['.', '--help'])).stdout.replace(/\n$/, '').split('\n');
  assert.ok(dotHelpLines.length <= 22, `expected <= 22 lines in pdd . --help, got ${dotHelpLines.length}`);
  const setupHelp = (await runHelp(['setup', '--help'])).stdout;
  assert.doesNotMatch(setupHelp, /--update/);

  // Autopilot start focused help exposes clean options
  const startHelp = renderHelp(['autopilot', 'start']);
  assert.match(startHelp, /--mode observe\|auto/);
  assert.match(startHelp, /--provider NAME/);
  assert.match(startHelp, /--once/);
  assert.doesNotMatch(startHelp, /--engine/);

  // Bare `pdd product` prints `pdd product --help` cleanly (exit 0, empty stderr)
  const bareProduct = await runHelp(['product']);
  const productHelp = await runHelp(['product', '--help']);
  assert.equal(bareProduct.exit, 0);
  assert.equal(bareProduct.stderr, '');
  assert.equal(bareProduct.stdout, productHelp.stdout);

  // Every top-level command family in PUBLIC_COMMAND_ROUTES is discoverable from `pdd help all`
  const allRootText = renderHelp([], '/opt/pdd', { all: true });
  const topWords = new Set(PUBLIC_COMMAND_ROUTES.map(r => r.prefix[0]).filter(w => w && w !== 'help'));
  for (const word of topWords) {
    assert.ok(word.startsWith('-') ? allRootText.includes(word) : allRootText.includes(`pdd ${word}`), `pdd help all mentions top-level command "${word}"`);
  }

  // Interactive TTY guard on `pdd mcp` prevents humans from hanging in a terminal
  const mcpStdout = sink(), mcpStderr = sink();
  const mcpExit = await runPdd(['mcp'], {
    stdin: { isTTY: true },
    stdout: Object.assign(mcpStdout, { isTTY: true }),
    stderr: mcpStderr,
  });
  assert.equal(mcpExit, 2);
  assert.equal(mcpStdout.text, '');
  assert.match(mcpStderr.text, /JSON-RPC over stdio/);
  assert.match(mcpStderr.text, /pdd setup/);
});
