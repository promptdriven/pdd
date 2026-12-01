import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import {
  MAX_AI_LINT_FINDINGS,
  applyVerifierDecisions,
  buildAdaptiveLintPrompt,
  buildVerifierPrompt,
  collectLinkedManifest,
  loadBaseTrustedReviewScope,
  normalizeQuoteText,
  rankAndCapFindings,
  runAdaptiveAiLint,
  selectReviewChecklists,
  verifyCandidateFindings,
  verifyQuoteOnDisk,
} from '../src/cli/ai-lint-engine.mjs';
import { parseArgv, CommandInputError } from '../src/argument-parser.mjs';
import { renderHelp, runPdd } from '../src/pdd-cli.mjs';

const sink = () => {
  let text = '';
  return { write(chunk) { text += String(chunk); return true; }, get text() { return text; } };
};

function writeRepoFile(repo, rel, content) {
  const full = join(repo, rel);
  mkdirSync(dirname(full), { recursive: true });
  writeFileSync(full, content, 'utf8');
}

function initGitRepo(repo) {
  const gitEnv = {
    ...process.env,
    GIT_AUTHOR_NAME: 'Test',
    GIT_AUTHOR_EMAIL: 'test@example.com',
    GIT_COMMITTER_NAME: 'Test',
    GIT_COMMITTER_EMAIL: 'test@example.com',
  };
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: repo, env: gitEnv });
  execFileSync('git', ['add', '.'], { cwd: repo, env: gitEnv });
  execFileSync('git', ['commit', '-q', '-m', 'init'], { cwd: repo, env: gitEnv });
  return gitEnv;
}

function makeTempRepo(t, prefix = 'pdd-ai-lint-engine-') {
  const scratch = realpathSync(mkdtempSync(join(tmpdir(), prefix)));
  t.after(() => rmSync(scratch, { recursive: true, force: true }));
  const repo = join(scratch, 'repo');
  const home = join(scratch, 'home');
  mkdirSync(repo, { recursive: true });
  mkdirSync(home, { recursive: true });
  return { scratch, repo, home, env: { PATH: process.env.PATH, HOME: home } };
}

test('ai-lint-engine: no-cap linked-file manifest collects >10 neighbors, reverse links, contracts, Stories, scenarios, tests, drawings, and graph facts', t => {
  const { repo } = makeTempRepo(t, 'pdd-ai-manifest-');

  // Create 8 outgoing neighbor prompts (exceeds old 4-file cap), plus 3 incoming reverse linkers,
  // 1 shared contract, 1 paired Story, 1 scenario JSON, 1 native test, 1 .ui.svg drawing, and a cycle + native-only layering violation!
  const outLinks = [];
  for (let i = 1; i <= 8; i += 1) {
    writeRepoFile(repo, `prompts/dep-${i}.prompt.md`, `# Dep ${i}\n\nProvides helper ${i}.\n\n## Dependencies\n\nNone.\n`);
    outLinks.push(`- [dep-${i}](dep-${i}.prompt.md)`);
  }
  writeRepoFile(repo, 'prompts/adapter.prompt.md', '---\nkind: native-only\nreason: Native DB adapter.\n---\n\n# Adapter\n\n## Ports\n\n- `store.write`\n\n## Dependencies\n\n- [hub](hub.prompt.md)\n');
  writeRepoFile(repo, 'contracts/order.md', '# Order Contract\n\nShared schema for orders.\n');
  writeRepoFile(repo, 'views/hub.ui.svg', '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 200 100"><title>Hub</title></svg>\n');
  writeRepoFile(repo, 'prompts/hub.prompt.md', [
    '# Hub',
    '',
    'Own `src/hub.mjs`. Render ![Hub UI](../views/hub.ui.svg).',
    'Follow [order contract](../contracts/order.md).',
    '',
    '## Dependencies',
    '',
    ...outLinks,
    '- [adapter](adapter.prompt.md)',
    '',
  ].join('\n'));
  writeRepoFile(repo, 'src/hub.mjs', '// Prompt: prompts/hub.prompt.md\n\nexport const hub = () => "ok";\n');
  for (let j = 1; j <= 3; j += 1) {
    writeRepoFile(repo, `prompts/caller-${j}.prompt.md`, `# Caller ${j}\n\nCalls hub.\n\n## Dependencies\n\n- [hub](hub.prompt.md)\n`);
  }
  writeRepoFile(repo, 'user_stories/hub-flow.md', '# Hub flow\n\nAs an operator, I want hub to run.\n\n## Acceptance criteria\n\n1. Hub returns ok.\n');
  writeRepoFile(repo, 'tests/hub-flow.json', JSON.stringify({ entry_path: 'prompts/hub.prompt.md', steps: [] }, null, 2));
  writeRepoFile(repo, 'test/hub.test.mjs', 'import test from "node:test";\n// tests prompts/hub.prompt.md\ntest("hub", () => {});\n');

  initGitRepo(repo);

  const allowedFiles = [
    ...Array.from({ length: 8 }, (_, i) => `prompts/dep-${i + 1}.prompt.md`),
    'prompts/adapter.prompt.md',
    'contracts/order.md',
    'views/hub.ui.svg',
    'prompts/hub.prompt.md',
    'src/hub.mjs',
    'prompts/caller-1.prompt.md',
    'prompts/caller-2.prompt.md',
    'prompts/caller-3.prompt.md',
    'user_stories/hub-flow.md',
    'tests/hub-flow.json',
    'test/hub.test.mjs',
  ].sort();

  const hubRaw = readFileSync(join(repo, 'prompts/hub.prompt.md'), 'utf8');
  const { manifest, graphFacts } = collectLinkedManifest({
    realRoot: repo,
    allowedFiles,
    targets: [{ path: 'prompts/hub.prompt.md', kind: 'prompt', raw: hubRaw, lines: 20, isNew: false, nativeOnly: false }],
  });

  // Zero arbitrary 4-file cap: all 8 dep prompts + adapter + contract + svg are in outgoing_links!
  assert.equal(manifest.outgoing_links.length, 11, `expected all 11 outgoing links, got ${manifest.outgoing_links.length}`);
  assert.equal(manifest.incoming_links.length, 4, 'all 3 callers + adapter reverse-link to hub');
  assert.deepEqual(manifest.contracts, ['contracts/order.md']);
  assert.deepEqual(manifest.svg_drawings, ['views/hub.ui.svg']);
  assert.deepEqual(manifest.paired_stories, ['user_stories/hub-flow.md']);
  assert.deepEqual(manifest.paired_scenarios, ['tests/hub-flow.json']);
  assert.deepEqual(manifest.paired_tests, ['test/hub.test.mjs']);
  assert.deepEqual(manifest.owned_code, ['src/hub.mjs']);
  assert.ok(manifest.all_linked.length >= 17, `unbounded all_linked expected >= 17, got ${manifest.all_linked.length}`);

  // Graph facts: cycle hub <-> adapter AND checkable -> native-only layering violation detected
  assert.equal(graphFacts.cycles.length, 1);
  assert.deepEqual(graphFacts.cycles[0], ['prompts/adapter.prompt.md', 'prompts/hub.prompt.md', 'prompts/adapter.prompt.md']);
  assert.deepEqual(graphFacts.layering_violations, [{
    from: 'prompts/hub.prompt.md',
    to: 'prompts/adapter.prompt.md',
    rule: 'checkable-depends-on-native-only',
  }]);
  assert.deepEqual(graphFacts.native_only_targets, ['prompts/adapter.prompt.md']);
});

test('ai-lint-engine: adaptive checklist router picks exact checklists (design ONLY on new or >350 lines, never normal edits)', () => {
  // 1. Plain existing small standalone prompt -> ONLY contract (NO interfaces, trace, abuse, design)
  const plainTarget = {
    path: 'prompts/greet.prompt.md',
    kind: 'prompt',
    raw: '# Greet\n\nReturn "hello" for a name.\n\n## Dependencies\n\nNone.\n',
    lines: 7,
    isNew: false,
    nativeOnly: false,
  };
  const plain = selectReviewChecklists({
    mode: 'adaptive',
    targets: [plainTarget],
    manifest: { outgoing_links: [], incoming_links: [], contracts: [], paired_stories: [], paired_scenarios: [], paired_tests: [] },
    graphFacts: { native_only_targets: [] },
  });
  assert.deepEqual(plain.checklists, ['contract']);

  // 2. Existing small prompt with money + ports + outgoing links + paired Story -> contract, interfaces, trace, abuse (still NO design!)
  const richTarget = {
    path: 'prompts/billing.prompt.md',
    kind: 'prompt',
    raw: '# Billing\n\nCharge invoice fee via `ledger.post`.\n\n## Ports\n\n- `ledger.post`\n',
    lines: 45,
    isNew: false,
    nativeOnly: false,
  };
  const rich = selectReviewChecklists({
    mode: 'adaptive',
    targets: [richTarget],
    manifest: { outgoing_links: ['prompts/tax.prompt.md'], incoming_links: [], contracts: [], paired_stories: ['user_stories/bill.md'], paired_scenarios: [], paired_tests: [] },
    graphFacts: { native_only_targets: [] },
  });
  assert.deepEqual(rich.checklists, ['contract', 'interfaces', 'trace', 'abuse']);
  assert.equal(rich.reasons.abuse.includes('ports'), false, 'generic ports alone must not trigger abuse');
  assert.ok(rich.reasons.abuse.includes('money_pricing'));

  // 2b. Harmless pure prompt mentioning ## Ports with no auth/money/security/native-only -> does NOT trigger abuse
  const portsOnlyTarget = {
    path: 'prompts/weather.prompt.md',
    kind: 'prompt',
    raw: '# Weather\n\nFetch forecast via `weather.get`.\n\n## Ports\n\n- `weather.get`\n',
    lines: 12,
    isNew: false,
    nativeOnly: false,
  };
  const portsOnly = selectReviewChecklists({
    mode: 'adaptive',
    targets: [portsOnlyTarget],
    manifest: {},
    graphFacts: {},
  });
  assert.deepEqual(portsOnly.checklists, ['contract']);

  // 2c. Finder prompt enforces single-finding-per-root-defect priority and verify prompt explicitly keeps valid trace findings
  const finderPrompt = buildAdaptiveLintPrompt({
    mode: 'adaptive',
    checklistDocs: [{ name: 'contract', text: '# Contract' }],
    targets: [plainTarget],
    manifest: {},
    graphFacts: {},
  });
  assert.match(finderPrompt, /AT MOST ONE finding per root defect/i);
  assert.match(finderPrompt, /"interfaces" > "abuse" > "trace" > "contract" > "design"/);
  assert.doesNotMatch(finderPrompt, /REQUIRED TOOL STEP \(interfaces\)/);
  assert.doesNotMatch(finderPrompt, /REQUIRED TOOL STEP \(trace\)/);

  const crossFinderPrompt = buildAdaptiveLintPrompt({
    mode: 'adaptive',
    checklistDocs: [
      { name: 'contract', text: '# Contract' },
      { name: 'interfaces', text: '# Interfaces' },
      { name: 'trace', text: '# Trace' },
    ],
    targets: [plainTarget],
    manifest: { outgoing_links: ['prompts/other.prompt.md'], paired_scenarios: ['tests/greet.json'] },
    graphFacts: {},
  });
  assert.match(crossFinderPrompt, /REQUIRED TOOL STEP \(interfaces\): Before emitting JSON, actually read the linked neighbor prompts\/contracts/);
  assert.match(crossFinderPrompt, /REQUIRED TOOL STEP \(trace\): Before emitting JSON, actually read the paired Stories, scenario\/test files, and owned code/);

  const verifyPrompt = buildVerifierPrompt({
    candidates: [{ id: 'C1', checklist: 'trace', file: 'prompts/a.prompt.md', line: 1, quote: 'q', message: 'm' }],
    targets: [plainTarget],
    manifest: {},
  });
  assert.match(verifyPrompt, /For "trace" findings: KEEP if a concrete prompt rule, Story acceptance criterion, or product\/map\.md rule genuinely has no covering test\/scenario step or contradicts its paired Story\/test/i);

  // 3. Brand-new prompt -> adds design
  const newRes = selectReviewChecklists({
    mode: 'adaptive',
    targets: [{ ...plainTarget, isNew: true }],
    manifest: {},
    graphFacts: {},
  });
  assert.deepEqual(newRes.checklists, ['contract', 'design']);

  // 4. Existing huge prompt (> 350 lines) -> adds design
  const hugeRes = selectReviewChecklists({
    mode: 'adaptive',
    targets: [{ ...plainTarget, isNew: false, lines: 351 }],
    manifest: {},
    graphFacts: {},
  });
  assert.deepEqual(hugeRes.checklists, ['contract', 'design']);

  // 5. Existing 350-line prompt (not > 350) -> does NOT trigger design
  const boundaryRes = selectReviewChecklists({
    mode: 'adaptive',
    targets: [{ ...plainTarget, isNew: false, lines: 350 }],
    manifest: {},
    graphFacts: {},
  });
  assert.deepEqual(boundaryRes.checklists, ['contract']);

  // 6. single and single-verify modes ALWAYS select ONLY contract
  for (const mode of ['single', 'single-verify']) {
    const res = selectReviewChecklists({
      mode,
      targets: [{ ...richTarget, isNew: true, lines: 500 }],
      manifest: { outgoing_links: ['a.md'], paired_stories: ['b.md'] },
      graphFacts: { native_only_targets: ['a.md'] },
    });
    assert.deepEqual(res.checklists, ['contract']);
  }
});

test('ai-lint-engine: normalized verbatim quote verifier handles smart quotes, collapsed whitespace, shifted lines, full-file fallback, and cross-file both-side verification', t => {
  const { repo } = makeTempRepo(t, 'pdd-ai-quotes-');
  const lines = Array.from({ length: 30 }, (_, i) => `Line ${i + 1} filler prose.`);
  lines[4] = 'Refuse “negative”   amounts with ‘invalid_amount’ and exit 1.';
  lines[24] = 'Timeout ceiling is <= 30 seconds on retry.';
  writeRepoFile(repo, 'prompts/a.prompt.md', `${lines.join('\n')}\n`);
  writeRepoFile(repo, 'prompts/b.prompt.md', '# B\n\nTimeout ceiling is < 30 seconds on retry.\n');

  assert.equal(normalizeQuoteText('  “hello”\t\n‘world’  '), '"hello" \'world\'');

  // Smart quotes + whitespace normalization + shifted hint line (reported line 8, actual line 5)
  const shifted = verifyQuoteOnDisk({
    realRoot: repo,
    relPath: 'prompts/a.prompt.md',
    quote: 'Refuse "negative" amounts with \'invalid_amount\' and exit 1.',
    hintLine: 8,
  });
  assert.equal(shifted.verified, true);
  assert.equal(shifted.matchedLine, 5);
  assert.equal(shifted.matchKind, 'shifted-line');

  // Far-away full-file fallback (reported line 2, actual line 25 -> outside ±10 window)
  const fullFallback = verifyQuoteOnDisk({
    realRoot: repo,
    relPath: 'prompts/a.prompt.md',
    quote: 'Timeout ceiling is <= 30 seconds',
    hintLine: 2,
  });
  assert.equal(fullFallback.verified, true);
  assert.equal(fullFallback.matchedLine, 25);
  assert.equal(fullFallback.matchKind, 'full-file');

  // Cross-file verification: keeps valid pair, drops missing cross_file_quote, fabricated cross_file_quote, same-file interfaces, and fabricated primary quote
  const res = verifyCandidateFindings({
    realRoot: repo,
    candidates: [
      {
        checklist: 'interfaces',
        severity: 'high',
        file: 'prompts/a.prompt.md',
        line: 2,
        quote: 'Timeout ceiling is <= 30 seconds',
        cross_file: 'prompts/b.prompt.md',
        cross_file_line: 1,
        cross_file_quote: 'Timeout ceiling is < 30 seconds',
        message: 'Boundary comparison mismatch (<= vs <).',
        suggestion: 'Align both files on <= 30 seconds.',
      },
      {
        checklist: 'interfaces',
        severity: 'high',
        file: 'prompts/a.prompt.md',
        line: 25,
        quote: 'Timeout ceiling is <= 30 seconds',
        message: 'Missing second-file quote must be dropped.',
        suggestion: 'Cite both files.',
      },
      {
        checklist: 'interfaces',
        severity: 'high',
        file: 'prompts/a.prompt.md',
        line: 25,
        quote: 'Timeout ceiling is <= 30 seconds',
        cross_file: 'prompts/b.prompt.md',
        cross_file_line: 3,
        cross_file_quote: 'FABRICATED QUOTE NOT ON DISK',
        message: 'Unverified cross quote must be dropped.',
        suggestion: 'Verify on disk.',
      },
      {
        checklist: 'interfaces',
        severity: 'high',
        file: 'prompts/a.prompt.md',
        line: 25,
        quote: 'Timeout ceiling is <= 30 seconds',
        cross_file: 'prompts/a.prompt.md',
        cross_file_line: 5,
        cross_file_quote: 'Refuse "negative" amounts',
        message: 'Same file cannot be an interfaces cross-file finding.',
        suggestion: 'Use contract checklist.',
      },
      {
        checklist: 'contract',
        severity: 'medium',
        file: 'prompts/a.prompt.md',
        line: 5,
        quote: 'THIS QUOTE DOES NOT EXIST ANYWHERE',
        message: 'Hallucinated primary quote must be dropped.',
        suggestion: 'Drop it.',
      },
    ],
  });

  assert.equal(res.raw_candidates, 5);
  assert.equal(res.quote_verified, 1);
  assert.equal(res.quote_dropped, 4);
  assert.equal(res.verified[0].line, 25, 'matched line rewritten to exact disk line');
  assert.equal(res.verified[0].cross_file_line, 3, 'cross_file_line rewritten to exact disk line');
});

test('ai-lint-engine: standalone run uses read-only repo access (disableTools: false), fresh second-eyes verifier funnel, 7-cap, advisory exit 0, visible drop counts, and SHA-256 cache', async t => {
  const { repo, env } = makeTempRepo(t, 'pdd-ai-funnel-');
  const bodyLines = Array.from({ length: 12 }, (_, i) => `Rule ${i + 1}: Handle case ${i + 1} with explicit code E${i + 1}.`);
  writeRepoFile(repo, 'prompts/pay.prompt.md', `# Payments\n\nOwn \`src/pay.mjs\`.\n\n## Ports\n\n- \`ledger.post\`\n\n${bodyLines.join('\n')}\n\n## Dependencies\n\n- [tax](tax.prompt.md)\n`);
  writeRepoFile(repo, 'prompts/tax.prompt.md', '# Tax\n\nCompute tax rate in minor units.\n\n## Dependencies\n\nNone.\n');
  writeRepoFile(repo, 'src/pay.mjs', '// Prompt: prompts/pay.prompt.md\n\nexport const pay = () => 0;\n');
  initGitRepo(repo);

  // Build 11 raw candidates: 2 unverified quotes (dropped by quote verifier), 9 verified -> verifier drops 1 -> 8 kept -> cap7 drops 1 -> 7 final!
  const rawFindings = [
    ...Array.from({ length: 9 }, (_, i) => ({
      checklist: i === 0 ? 'abuse' : 'contract',
      severity: i < 3 ? 'high' : 'medium',
      file: 'prompts/pay.prompt.md',
      line: 1, // shifted intentionally; real line is 9+i
      quote: `Rule ${i + 1}: Handle case ${i + 1} with explicit code E${i + 1}.`,
      message: `Real issue ${i + 1} in payment rule.`,
      suggestion: `Fix payment rule ${i + 1}.`,
      ...(i === 0 ? { test_idea: 'Submit negative amount -100; expect error E1 and zero ledger writes.' } : {}),
    })),
    {
      checklist: 'contract',
      severity: 'high',
      file: 'prompts/pay.prompt.md',
      line: 9,
      quote: 'NONEXISTENT HALLUCINATED LINE 1',
      message: 'Fake 1.',
      suggestion: 'Nope.',
    },
    {
      checklist: 'contract',
      severity: 'high',
      file: 'prompts/pay.prompt.md',
      line: 10,
      quote: 'NONEXISTENT HALLUCINATED LINE 2',
      message: 'Fake 2.',
      suggestion: 'Nope.',
    },
  ];

  const calls = [];
  const fakeAgent = async (cmd, args, opts) => {
    calls.push({ cmd, args, cwd: opts.cwd, input: opts.input });
    if (calls.length === 1) {
      return { code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: rawFindings }) }), stderr: '' };
    }
    // Pass 2: fresh second-eyes verifier drops C9 as stylistic, keeps C1..C8
    return {
      code: 0,
      stdout: JSON.stringify({
        result: JSON.stringify({
          decisions: [
            ...Array.from({ length: 8 }, (_, i) => ({ id: `C${i + 1}`, verdict: 'keep', reason: 'Verified real flaw.' })),
            { id: 'C9', verdict: 'drop', reason: 'Weak stylistic nitpick.' },
          ],
        }),
      }),
      stderr: '',
    };
  };

  // Run 1: adaptive mode via claude provider -> verify read-only repo access + full funnel + advisory exit 0
  const out1 = sink(), err1 = sink();
  const code1 = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/pay.prompt.md'], provider: 'claude', json: true, env },
    { stdout: out1, stderr: err1, runAgentProcess: fakeAgent },
  );
  assert.equal(code1, 0, `AI warnings must be advisory exit 0: ${err1.text}`);
  assert.equal(calls.length, 2, 'adaptive mode invokes Pass 1 + fresh second-eyes verifier Pass 2');
  assert.equal(calls[0].cmd, 'claude');
  assert.equal(calls[0].cwd, repo, 'standalone mode runs in repo root for read-only access (disableTools: false)');
  assert.equal(calls[0].args[calls[0].args.indexOf('--tools') + 1], 'Read,Glob,Grep');
  assert.equal(calls[1].cwd, repo, 'verifier also runs read-only in repo root');

  const json1 = JSON.parse(out1.text);
  assert.equal(json1.schema_version, 'pdd.ai-lint.v2');
  assert.equal(json1.advisory_only, true);
  assert.equal(json1.ai_status, 'ok');
  assert.equal(json1.cached, false);
  assert.deepEqual(json1.checklists, ['contract', 'interfaces', 'abuse']);
  assert.deepEqual(json1.funnel, {
    raw_candidates: 11,
    quote_verified: 9,
    quote_dropped: 2,
    verifier_ran: true,
    verifier_kept: 8,
    verifier_dropped: 1,
    cap7_dropped: 1,
    final_count: MAX_AI_LINT_FINDINGS,
  });
  assert.equal(json1.findings.length, 8, 'JSON output includes all verified findings without truncating');
  assert.equal(json1.findings[0].checklist, 'abuse');
  assert.match(json1.findings[0].test_idea, /negative amount -100/);
  assert.equal(existsSync(join(repo, '.pdd')), false, 'pdd lint --ai must never create .pdd/ inside user repo');
  assert.equal(existsSync(join(env.HOME, '.cache', 'pdd', 'lint', `${json1.cache_key}.json`)), true, 'cache lives outside user repo');

  // Run 2 (text output, same inputs): hits SHA-256 cache (0 new AI calls!) and prints visible drop counts!
  const out2 = sink(), err2 = sink();
  const code2 = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/pay.prompt.md'], provider: 'claude', json: false, env },
    { stdout: out2, stderr: err2, runAgentProcess: fakeAgent },
  );
  assert.equal(code2, 0);
  assert.equal(calls.length, 2, 'identical inputs must hit cache with 0 AI calls');
  assert.match(out2.text, /2 findings dropped \(unverified quote\)/);
  assert.match(out2.text, /1 findings dropped \(second-eyes verifier\)/);
  assert.match(out2.text, /1 lower-priority finding\(s\) omitted \(cap 7/);
  assert.match(out2.text, /cached/);

  // Run 3: edit linked neighbor tax.prompt.md -> cache invalidates automatically!
  writeRepoFile(repo, 'prompts/tax.prompt.md', '# Tax\n\nCompute tax rate in integer cents (updated).\n\n## Dependencies\n\nNone.\n');
  let callsAfterEdit = 0;
  const out3 = sink();
  const code3 = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/pay.prompt.md'], provider: 'claude', json: true, env },
    {
      stdout: out3,
      stderr: sink(),
      runAgentProcess: async () => {
        callsAfterEdit += 1;
        return { code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: [] }) }), stderr: '' };
      },
    },
  );
  assert.equal(code3, 0);
  assert.equal(callsAfterEdit, 1, 'editing a linked neighbor must invalidate the SHA-256 cache');
  const json3 = JSON.parse(out3.text);
  assert.notEqual(json3.cache_key, json1.cache_key);
  assert.equal(json3.cached, false);

  // Run 4: PDD_AI_LINT_NO_CACHE=1 skips cache even on identical inputs
  let callsNoCache = 0;
  const code4 = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/pay.prompt.md'], provider: 'claude', json: true, env: { ...env, PDD_AI_LINT_NO_CACHE: '1' } },
    {
      stdout: sink(),
      stderr: sink(),
      runAgentProcess: async () => {
        callsNoCache += 1;
        return { code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: [] }) }), stderr: '' };
      },
    },
  );
  assert.equal(code4, 0);
  assert.equal(callsNoCache, 1, 'PDD_AI_LINT_NO_CACHE=1 must bypass cache');
});

test('ai-lint-engine: PDD_AI_LINT_MODE arms (single vs single-verify vs adaptive) and PDD_AI_LINT_VERIFY_MIN=1', async t => {
  const { repo, env } = makeTempRepo(t, 'pdd-ai-modes-');
  writeRepoFile(repo, 'prompts/calc.prompt.md', '# Calc\n\nRule one: divide by zero returns null.\n\n## Dependencies\n\nNone.\n');
  initGitRepo(repo);

  const singleFinding = [{
    checklist: 'contract',
    severity: 'medium',
    file: 'prompts/calc.prompt.md',
    line: 3,
    quote: 'Rule one: divide by zero returns null.',
    message: 'Unclear behavior for NaN.',
    suggestion: 'Specify NaN refusal.',
  }];

  // Arm A (single): skips verifier even when >= 2 verified findings exist
  let singleCalls = 0;
  const outA = sink();
  const codeA = await runAdaptiveAiLint(
    { cwd: repo, provider: 'claude', json: true, env: { ...env, PDD_AI_LINT_MODE: 'single', PDD_AI_LINT_NO_CACHE: '1' } },
    {
      stdout: outA,
      stderr: sink(),
      runAgentProcess: async () => {
        singleCalls += 1;
        return { code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: [singleFinding[0], { ...singleFinding[0], message: 'Second note.' }] }) }), stderr: '' };
      },
    },
  );
  assert.equal(codeA, 0);
  assert.equal(singleCalls, 1, 'Arm A (single) never invokes verifier');
  assert.equal(JSON.parse(outA.text).funnel.verifier_ran, false);

  // Arm B (single-verify): Adaptive Gate runs Pass 2 on 1 medium finding, skips Pass 2 on 1 high non-design finding; explicit PDD_AI_LINT_VERIFY_MIN=1 forces Pass 2 even on 1 high finding!
  const singleHighFinding = [{ ...singleFinding[0], severity: 'high' }];
  let armBHighSkipCalls = 0;
  await runAdaptiveAiLint(
    { cwd: repo, provider: 'claude', json: true, env: { ...env, PDD_AI_LINT_MODE: 'single-verify', PDD_AI_LINT_NO_CACHE: '1' } },
    {
      stdout: sink(),
      stderr: sink(),
      runAgentProcess: async () => {
        armBHighSkipCalls += 1;
        return { code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: singleHighFinding }) }), stderr: '' };
      },
    },
  );
  assert.equal(armBHighSkipCalls, 1, 'Adaptive Gate skips Pass 2 on a single Step-4-verified high non-design finding');

  let armBMediumVerifyCalls = 0;
  await runAdaptiveAiLint(
    { cwd: repo, provider: 'claude', json: true, env: { ...env, PDD_AI_LINT_MODE: 'single-verify', PDD_AI_LINT_NO_CACHE: '1' } },
    {
      stdout: sink(),
      stderr: sink(),
      runAgentProcess: async () => {
        armBMediumVerifyCalls += 1;
        if (armBMediumVerifyCalls === 1) return { code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: singleFinding }) }), stderr: '' };
        return { code: 0, stdout: JSON.stringify({ result: JSON.stringify({ decisions: [{ id: 'C1', verdict: 'keep', reason: 'Valid.' }] }) }), stderr: '' };
      },
    },
  );
  assert.equal(armBMediumVerifyCalls, 2, 'Adaptive Gate verifies a single medium finding');

  let armBMin1Calls = 0;
  const outBMin1 = sink();
  await runAdaptiveAiLint(
    { cwd: repo, provider: 'claude', json: true, env: { ...env, PDD_AI_LINT_MODE: 'single-verify', PDD_AI_LINT_VERIFY_MIN: '1', PDD_AI_LINT_NO_CACHE: '1' } },
    {
      stdout: outBMin1,
      stderr: sink(),
      runAgentProcess: async () => {
        armBMin1Calls += 1;
        if (armBMin1Calls === 1) return { code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: singleHighFinding }) }), stderr: '' };
        return { code: 0, stdout: JSON.stringify({ result: JSON.stringify({ decisions: [{ id: 'C1', verdict: 'drop', reason: 'Not a real bug.' }] }) }), stderr: '' };
      },
    },
  );
  assert.equal(armBMin1Calls, 2, 'PDD_AI_LINT_VERIFY_MIN=1 forces fresh verifier even on 1 high finding');
  const parsedB = JSON.parse(outBMin1.text);
  assert.equal(parsedB.funnel.verifier_ran, true);
  assert.equal(parsedB.funnel.verifier_dropped, 1);
  assert.equal(parsedB.findings.length, 0);

  // Invalid PDD_AI_LINT_MODE fails fast with exit 2
  const badErr = sink();
  const badCode = await runAdaptiveAiLint({ cwd: repo, env: { ...env, PDD_AI_LINT_MODE: 'bogus-arm' } }, { stdout: sink(), stderr: badErr });
  assert.equal(badCode, 2);
  assert.match(badErr.text, /Unsupported PDD_AI_LINT_MODE/);
});

test('ai-lint-engine: fail-visible incomplete/unavailable runs never print green 0 issues and never cache, while offline Tier-0 errors still exit 1', async t => {
  const { repo, env } = makeTempRepo(t, 'pdd-ai-fail-visible-');
  writeRepoFile(repo, 'prompts/ok.prompt.md', '# Ok\n\nOwn `src/ok.mjs`. Return 1.\n\n## Dependencies\n\nNone.\n');
  writeRepoFile(repo, 'src/ok.mjs', '// Prompt: prompts/ok.prompt.md\n\nexport const ok = () => 1;\n');
  initGitRepo(repo);

  // 1. Provider returns unparseable garbage -> NEVER prints "0 advisory findings", prints AI lint incomplete/unavailable, does NOT write cache!
  const outBad = sink(), errBad = sink();
  const codeBad = await runAdaptiveAiLint(
    { cwd: repo, provider: 'claude', json: false, env },
    { stdout: outBad, stderr: errBad, runAgentProcess: async () => ({ code: 0, stdout: 'garbage not json', stderr: '' }) },
  );
  assert.equal(codeBad, 0, 'provider outage stays advisory exit 0 when Tier-0 is clean');
  assert.match(errBad.text, /AI lint incomplete\/unavailable \(claude \[personal\]\)/);
  assert.doesNotMatch(outBad.text, /0 advisory findings|PASS/);
  const cacheDir = join(env.HOME, '.cache', 'pdd', 'lint');
  assert.equal(existsSync(cacheDir) ? readdirSync(cacheDir).length : 0, 0, 'failed runs must NEVER be cached');

  // 2. Offline Tier-0 structural error (broken dependency link) causes exit 1 even when AI has 0 warnings!
  writeRepoFile(repo, 'prompts/broken-dep.prompt.md', '# Broken\n\n## Dependencies\n- [Ghost](ghost.prompt.md)\n');
  const outT0 = sink(), errT0 = sink();
  const codeT0 = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/broken-dep.prompt.md'], provider: 'claude', json: true, env: { ...env, PDD_AI_LINT_NO_CACHE: '1' } },
    { stdout: outT0, stderr: errT0, runAgentProcess: async () => ({ code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: [] }) }), stderr: '' }) },
  );
  assert.equal(codeT0, 1, 'offline Tier-0 structural errors must still exit 1');
  const parsedT0 = JSON.parse(outT0.text);
  assert.equal(parsedT0.ok, false);
  assert.ok(parsedT0.tier0_errors.length >= 1);
});

test('ai-lint-engine: review.scope is read from merge-base pdd.json and ignores untrusted working-tree overrides', t => {
  const { repo } = makeTempRepo(t, 'pdd-ai-scope-');
  writeRepoFile(repo, 'pdd.json', JSON.stringify({ review: { scope: { include: ['prompts/core/**'], exclude: ['prompts/core/skip.prompt.md'] } } }, null, 2));
  writeRepoFile(repo, 'prompts/core/a.prompt.md', '# Core A\n\nRule A.\n\n## Dependencies\n\nNone.\n');
  writeRepoFile(repo, 'prompts/core/skip.prompt.md', '# Skip\n\nSkipped.\n\n## Dependencies\n\nNone.\n');
  writeRepoFile(repo, 'prompts/other/b.prompt.md', '# Other B\n\nRule B.\n\n## Dependencies\n\nNone.\n');
  const gitEnv = initGitRepo(repo);

  // Create feature branch and attempt to widen/clear review.scope in working-tree pdd.json
  execFileSync('git', ['checkout', '-q', '-b', 'feat/tamper'], { cwd: repo, env: gitEnv });
  writeRepoFile(repo, 'pdd.json', JSON.stringify({ review: { scope: { include: ['prompts/other/**'] } } }, null, 2));

  const scope = loadBaseTrustedReviewScope(repo, { baseRef: 'main' });
  assert.ok(scope, 'loads merge-base review.scope');
  assert.deepEqual(scope.include, ['prompts/core/**']);
  assert.deepEqual(scope.exclude, ['prompts/core/skip.prompt.md']);
});

test('ai-lint-engine: CLI strict 2-command UX, hidden plumbing round-trip (--ai-emit-pack -> --ai-emit-verify -> --ai-apply), and legacy --codex compatibility', async t => {
  const { repo, scratch, env } = makeTempRepo(t, 'pdd-ai-cli-');
  writeRepoFile(repo, 'prompts/app.prompt.md', '# App\n\nOwn `src/app.mjs`.\nReturn 400 on blank input.\n\n## Dependencies\n\nNone.\n');
  writeRepoFile(repo, 'src/app.mjs', '// Prompt: prompts/app.prompt.md\n\nexport const app = () => 400;\n');
  initGitRepo(repo);

  // 1. Strict 2-command UX: pdd lint & pdd lint --ai present; NO pdd review, NO --deep, NO --upstream, NO --dismiss
  const rootHelp = renderHelp([]);
  const lintHelp = renderHelp(['lint']);
  assert.match(rootHelp, /pdd lint --ai/);
  assert.match(lintHelp, /pdd lint --ai/);
  for (const forbidden of ['pdd review', '--deep', '--upstream', '--dismiss', '--codex', '--emit-v1', '--ai-emit-pack', '--ai-emit-verify', '--ai-apply']) {
    assert.equal(rootHelp.includes(forbidden), false, `root help must not expose ${forbidden}`);
    assert.equal(lintHelp.includes(forbidden), false, `lint help must not expose ${forbidden}`);
  }
  assert.throws(() => parseArgv(['review']), CommandInputError);
  assert.throws(() => parseArgv(['lint', '--ai', '--deep']), CommandInputError);
  assert.throws(() => parseArgv(['lint', '--codex']), CommandInputError);
  assert.throws(() => parseArgv(['lint', '--emit-v1']), CommandInputError);
  // --provider accepts named agents.json entries at parse time; unknown ones fail cleanly at resolution time with exit 2.
  const unknownProvErr = sink();
  assert.equal(await runPdd(['lint', '--ai', '--provider', 'agy', 'prompts/app.prompt.md'], { cwd: repo, env, stdout: sink(), stderr: unknownProvErr }), 2);
  assert.match(unknownProvErr.text, /Unsupported --provider/i);

  // 2. Hidden plumbing round-trip via runPdd (0 nested CLI calls!)
  const packOut = sink(), packErr = sink();
  const packCode = await runPdd(['lint', '--ai', '--ai-emit-pack', 'prompts/app.prompt.md'], { cwd: repo, env, stdout: packOut, stderr: packErr });
  assert.equal(packCode, 0, packErr.text);
  const pack = JSON.parse(packOut.text);
  assert.equal(pack.schema_version, 'pdd.ai-lint-pack.v1');
  assert.equal(pack.cache_hit, false);
  assert.match(pack.prompt, /Return 400 on blank input/);

  const rawPass1File = join(scratch, 'pass1.json');
  writeFileSync(rawPass1File, JSON.stringify({
    findings: [
      {
        checklist: 'contract',
        severity: 'high',
        file: 'prompts/app.prompt.md',
        line: 4,
        quote: 'Return 400 on blank input.',
        message: 'Does not define non-string input handling.',
        suggestion: 'State behavior for null and non-string input.',
      },
      {
        checklist: 'contract',
        severity: 'low',
        file: 'prompts/app.prompt.md',
        line: 4,
        quote: 'Return 400 on blank input.',
        message: 'Nitpick wording.',
        suggestion: 'Reword.',
      },
      {
        checklist: 'contract',
        severity: 'high',
        file: 'prompts/app.prompt.md',
        line: 4,
        quote: 'FABRICATED QUOTE',
        message: 'Hallucinated.',
        suggestion: 'Drop.',
      },
    ],
  }));

  const verifyOut = sink(), verifyErr = sink();
  const verifyCode = await runPdd(['lint', '--ai', '--ai-emit-verify', rawPass1File, 'prompts/app.prompt.md'], { cwd: repo, env, stdout: verifyOut, stderr: verifyErr });
  assert.equal(verifyCode, 0, verifyErr.text);
  const verifyPack = JSON.parse(verifyOut.text);
  assert.equal(verifyPack.schema_version, 'pdd.ai-lint-verify-pack.v1');
  assert.equal(verifyPack.needs_verify, true);
  assert.equal(verifyPack.funnel.raw_candidates, 3);
  assert.equal(verifyPack.funnel.quote_verified, 2);
  assert.equal(verifyPack.funnel.quote_dropped, 1);

  const applyBundleFile = join(scratch, 'apply.json');
  writeFileSync(applyBundleFile, JSON.stringify({
    candidates: JSON.parse(readFileSync(rawPass1File, 'utf8')).findings,
    verifier: {
      decisions: [
        { id: 'C1', verdict: 'keep', reason: 'Missing null input contract.' },
        { id: 'C2', verdict: 'drop', reason: 'Stylistic nitpick.' },
      ],
    },
  }));

  const applyOut = sink(), applyErr = sink();
  const applyCode = await runPdd(['lint', '--ai', '--ai-apply', applyBundleFile, '--json', 'prompts/app.prompt.md'], { cwd: repo, env, stdout: applyOut, stderr: applyErr });
  assert.equal(applyCode, 0, applyErr.text);
  const applied = JSON.parse(applyOut.text);
  assert.equal(applied.schema_version, 'pdd.ai-lint.v2');
  assert.deepEqual(applied.funnel, {
    raw_candidates: 3,
    quote_verified: 2,
    quote_dropped: 1,
    verifier_ran: true,
    verifier_kept: 1,
    verifier_dropped: 1,
    cap7_dropped: 0,
    final_count: 1,
  });
  assert.equal(applied.findings[0].message, 'Does not define non-string input handling.');

  // Subsequent --ai-emit-pack now reports cache_hit: true!
  const pack2Out = sink();
  assert.equal(await runPdd(['lint', '--ai', '--ai-emit-pack', 'prompts/app.prompt.md'], { cwd: repo, env, stdout: pack2Out, stderr: sink() }), 0);
  assert.equal(JSON.parse(pack2Out.text).cache_hit, true);

  // 3. Conflicting flags fail cleanly with exit 2
  const conflictErr = sink();
  assert.equal(await runPdd(['lint', '--ai', '--remote'], { cwd: repo, env, stdout: sink(), stderr: conflictErr }), 2);
  assert.equal(await runPdd(['lint', '--ai', '--provider', 'claude', '--agent', 'codex'], { cwd: repo, env, stdout: sink(), stderr: sink() }), 2);
  assert.equal(await runPdd(['lint', '--provider', 'claude'], { cwd: repo, env, stdout: sink(), stderr: sink() }), 2);
  assert.equal(await runPdd(['lint', '--ai-emit-pack', '--ai-apply', applyBundleFile], { cwd: repo, env, stdout: sink(), stderr: sink() }), 2);

  // 4. --agent alias routes identically to --provider under pdd lint --ai
  let seenProvider = null;
  const aliasCode = await runPdd(
    ['lint', '--ai', '--agent', 'claude', '--json', 'prompts/app.prompt.md'],
    { cwd: repo, env, stdout: sink(), stderr: sink(), aiLint: { runAdaptiveAiLint: async input => { seenProvider = input.provider; return 0; } } },
  );
  assert.equal(aliasCode, 0);
  assert.equal(seenProvider, 'claude');

  // Direct unit check on applyVerifierDecisions + rankAndCapFindings helpers
  const dec = applyVerifierDecisions([{ id: 'C1', file: 'a', line: 1, checklist: 'contract', quote: 'q', message: 'm' }], [{ id: 'C1', verdict: 'drop', reason: 'weak' }]);
  assert.equal(dec.verifier_dropped, 1);
  const capped = rankAndCapFindings(Array.from({ length: 9 }, (_, i) => ({
    file: 'a', line: i + 1, checklist: 'contract', severity: 'low', quote: `q${i}`, message: `m${i}`,
  })));
  assert.equal(capped.findings.length, 7);
  assert.equal(capped.cap7_dropped, 2);
});

test('ai-lint-engine: accepts scenario .json, .ui.svg, app-map.json, app/maps/*.json, product/*.md, and owned code files as explicit targets while refusing ENOENT', async t => {
  const { repo, env } = makeTempRepo(t, 'pdd-ai-any-target-');

  writeRepoFile(repo, 'prompts/tempconv.prompt.md', '# Tempconv\n\nConvert Celsius to Fahrenheit.\n\n## Dependencies\n\nNone.\n');
  writeRepoFile(repo, 'user_stories/tempconv.md', '# Tempconv\n\nAs a scientist, I convert temperatures.\n\n## Acceptance criteria\n\n1. 0 C returns 32 F.\n');
  writeRepoFile(repo, 'tests/tempconv.json', JSON.stringify({ entry_path: 'prompts/tempconv.prompt.md', steps: [{ id: 's1', op: 'convert', input: { c: 0 } }] }, null, 2));

  writeRepoFile(repo, 'prompts/dashboard/metrics.prompt.md', '# Metrics\n\nRender ![Metrics](../dashboard/views/metrics__stacked.ui.svg).\n\n## Dependencies\n\nNone.\n');
  writeRepoFile(repo, 'prompts/dashboard/views/metrics__stacked.ui.svg', '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 800 400"><title>Metrics</title></svg>\n');
  writeRepoFile(repo, 'app/maps/barista.json', JSON.stringify({
    screens: [{ id: 'metrics', prompt_path: 'prompts/dashboard/metrics.prompt.md', drawing_path: 'prompts/dashboard/views/metrics__stacked.ui.svg' }],
  }, null, 2));
  writeRepoFile(repo, 'app-map.json', JSON.stringify({
    screens: [{ id: 'root', prompt_path: 'prompts/tempconv.prompt.md' }],
  }, null, 2));

  writeRepoFile(repo, 'prompts/delivery.prompt.md', '# Delivery\n\nOwn `src/delivery.mjs` and `bin/pdd.mjs`. Deliver messages safely.\n\n## Dependencies\n\nNone.\n');
  writeRepoFile(repo, 'src/delivery.mjs', '// Prompt: prompts/delivery.prompt.md\n\nexport const deliver = () => "sent";\n');
  writeRepoFile(repo, 'bin/pdd.mjs', '#!/usr/bin/env node\nconsole.log("pdd");\n');
  writeRepoFile(repo, 'pdd-bindings.json', JSON.stringify({
    schema_version: 'pdd.bindings.v1',
    modules: [{ module: 'bin/pdd.mjs', prompt: 'prompts/delivery.prompt.md' }],
  }, null, 2));
  writeRepoFile(repo, 'user_stories/delivery.md', '# Delivery\n\nAs an operator, I deliver notifications.\n\n## Acceptance criteria\n\n1. Deliver returns sent.\n');
  writeRepoFile(repo, 'tests/delivery.json', JSON.stringify({ entry_path: 'prompts/delivery.prompt.md', steps: [] }, null, 2));
  writeRepoFile(repo, 'product/map.md', '# Product Map\n\n- Core converter: `prompts/tempconv.prompt.md`\n');
  initGitRepo(repo);

  const emitPackFor = async words => {
    const out = sink(), err = sink();
    const code = await runAdaptiveAiLint(
      { cwd: repo, words, emitPack: true, env: { ...env, PDD_AI_LINT_NO_CACHE: '1' } },
      { stdout: out, stderr: err },
    );
    return { code, err: err.text, pack: code === 0 ? JSON.parse(out.text) : null };
  };

  // 1. Scenario .json target -> content in pack, paired prompt & Story discovered, trace auto-selected
  const scRes = await emitPackFor(['tests/tempconv.json']);
  assert.equal(scRes.code, 0, scRes.err);
  assert.equal(scRes.pack.targets[0].path, 'tests/tempconv.json');
  assert.equal(scRes.pack.targets[0].kind, 'scenario');
  assert.match(scRes.pack.prompt, /"entry_path": "prompts\/tempconv\.prompt\.md"/);
  assert.ok(scRes.pack.manifest.outgoing_links.includes('prompts/tempconv.prompt.md'));
  assert.ok(scRes.pack.manifest.paired_stories.includes('user_stories/tempconv.md'));
  assert.ok(scRes.pack.checklists.includes('trace'));

  // 2. .ui.svg target -> content in pack, linking prompt & app-map discovered, interfaces auto-selected
  const svgRes = await emitPackFor(['prompts/dashboard/views/metrics__stacked.ui.svg']);
  assert.equal(svgRes.code, 0, svgRes.err);
  assert.equal(svgRes.pack.targets[0].kind, 'svg');
  assert.match(svgRes.pack.prompt, /viewBox="0 0 800 400"/);
  assert.ok(svgRes.pack.manifest.incoming_links.includes('prompts/dashboard/metrics.prompt.md'));
  assert.ok(svgRes.pack.manifest.incoming_links.includes('app/maps/barista.json'));
  assert.ok(svgRes.pack.checklists.includes('interfaces'));

  // 3. app/maps/barista.json & app-map.json targets -> content in pack, prompts & svgs discovered, interfaces auto-selected
  const baristaRes = await emitPackFor(['app/maps/barista.json']);
  assert.equal(baristaRes.code, 0, baristaRes.err);
  assert.equal(baristaRes.pack.targets[0].kind, 'app-map');
  assert.ok(baristaRes.pack.manifest.outgoing_links.includes('prompts/dashboard/metrics.prompt.md'));
  assert.ok(baristaRes.pack.manifest.svg_drawings.includes('prompts/dashboard/views/metrics__stacked.ui.svg'));
  assert.ok(baristaRes.pack.checklists.includes('interfaces'));

  const rootMapRes = await emitPackFor(['app-map.json']);
  assert.equal(rootMapRes.code, 0, rootMapRes.err);
  assert.equal(rootMapRes.pack.targets[0].kind, 'app-map');
  assert.ok(rootMapRes.pack.manifest.outgoing_links.includes('prompts/tempconv.prompt.md'));
  assert.ok(rootMapRes.pack.manifest.paired_stories.includes('user_stories/tempconv.md'));
  assert.ok(rootMapRes.pack.checklists.includes('interfaces'));

  // 4. Owned code files (// Prompt: header AND pdd-bindings.json) -> content in pack, owning prompt + paired Story/scenario discovered, interfaces + trace auto-selected
  for (const codePath of ['src/delivery.mjs', 'bin/pdd.mjs']) {
    const codeRes = await emitPackFor([codePath]);
    assert.equal(codeRes.code, 0, `${codePath}: ${codeRes.err}`);
    assert.equal(codeRes.pack.targets[0].path, codePath);
    assert.equal(codeRes.pack.targets[0].kind, 'code');
    assert.ok(codeRes.pack.manifest.outgoing_links.includes('prompts/delivery.prompt.md'), `${codePath} links owning prompt`);
    assert.ok(codeRes.pack.manifest.paired_stories.includes('user_stories/delivery.md'), `${codePath} links paired Story`);
    assert.ok(codeRes.pack.manifest.paired_scenarios.includes('tests/delivery.json'), `${codePath} links paired scenario`);
    assert.ok(codeRes.pack.checklists.includes('interfaces'));
    assert.ok(codeRes.pack.checklists.includes('trace'));
  }

  // 5. product/map.md target discovers backticked prompt path
  const mapRes = await emitPackFor(['product/map.md']);
  assert.equal(mapRes.code, 0, mapRes.err);
  assert.ok(mapRes.pack.manifest.outgoing_links.includes('prompts/tempconv.prompt.md'));
  assert.ok(mapRes.pack.checklists.includes('trace'));

  // 6. Non-existent path (ENOENT) STILL fails with exit 2
  const missingRes = await emitPackFor(['prompts/does-not-exist.prompt.md']);
  assert.equal(missingRes.code, 2);
  assert.match(missingRes.err, /Target path not found/);
});

test('ai-lint-engine: cache lives OUTSIDE user repos (PDD_CACHE_DIR > XDG_CACHE_HOME > PDD_STATE_DIR) with zero repo writes and refuses symlinked cache dir', async t => {
  const { repo, scratch, env } = makeTempRepo(t, 'pdd-ai-cache-ext-');
  writeRepoFile(repo, 'prompts/clean.prompt.md', '# Clean\n\nReturn ok.\n\n## Dependencies\n\nNone.\n');
  initGitRepo(repo);

  const customCache = join(scratch, 'custom-pdd-cache');
  const out = sink(), err = sink();
  const code = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/clean.prompt.md'], provider: 'claude', json: true, env: { ...env, PDD_CACHE_DIR: customCache } },
    {
      stdout: out,
      stderr: err,
      runAgentProcess: async () => ({ code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: [] }) }), stderr: '' }),
    },
  );
  assert.equal(code, 0, err.text);
  const parsed = JSON.parse(out.text);
  assert.equal(existsSync(join(repo, '.pdd')), false, 'pdd lint --ai must never create .pdd/ inside user repo');
  assert.equal(existsSync(join(customCache, 'lint', `${parsed.cache_key}.json`)), true, 'cache written under PDD_CACHE_DIR/lint');
  const gitStatus = execFileSync('git', ['status', '--porcelain', '--ignored'], { cwd: repo, encoding: 'utf8' }).trim();
  assert.equal(gitStatus, '', `pdd lint --ai must leave user repo 100% untouched, got: ${gitStatus}`);

  // Symlinked external cache dir is refused without following the symlink
  const targetOutside = join(scratch, 'outside-dir');
  mkdirSync(targetOutside, { recursive: true });
  const symCacheParent = join(scratch, 'sym-cache');
  mkdirSync(symCacheParent, { recursive: true });
  const { symlinkSync } = await import('node:fs');
  symlinkSync(targetOutside, join(symCacheParent, 'lint'));

  const symOut = sink();
  const symCode = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/clean.prompt.md'], provider: 'claude', json: true, env: { ...env, PDD_CACHE_DIR: symCacheParent } },
    {
      stdout: symOut,
      stderr: sink(),
      runAgentProcess: async () => ({ code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: [] }) }), stderr: '' }),
    },
  );
  assert.equal(symCode, 0);
  const symParsed = JSON.parse(symOut.text);
  assert.equal(existsSync(join(targetOutside, `${symParsed.cache_key}.json`)), false, 'symlinked cache dir must refuse write');
});

test('ai-lint-engine: blind-review #2 — fails closed with exit 2 on leading-dash or unresolvable --diff/--base REF and surfaces Tier-0 errors under --diff', async t => {
  const { repo, env } = makeTempRepo(t, 'pdd-ai-base-trust-');
  writeRepoFile(repo, 'pdd.json', JSON.stringify({ review: { scope: ['prompts/**', 'user_stories/**'] } }, null, 2));
  writeRepoFile(repo, 'prompts/app.prompt.md', '# App\n\nReturn ok.\n\n## Dependencies\n\nNone.\n');
  const gitEnv = initGitRepo(repo);

  // Leading-dash and nonexistent explicit --diff / --base refs MUST fail closed with exit 2 (never fallback to HEAD!)
  for (const opts of [
    { diff: '--upload-pack=evil' },
    { baseRef: '-n' },
    { diff: 'nonexistent-branch-ref' },
    { baseRef: 'nonexistent-branch-ref' },
  ]) {
    const err = sink();
    const code = await runAdaptiveAiLint({ cwd: repo, emitPack: true, env, ...opts }, { stdout: sink(), stderr: err });
    assert.equal(code, 2, `${JSON.stringify(opts)} must fail closed with exit 2`);
    assert.match(err.text, /Invalid base ref|could not be resolved|not a valid branch, tag, or commit/i);
  }
  assert.equal(loadBaseTrustedReviewScope(repo, { baseRef: 'nonexistent-branch-ref' }), null, 'unresolvable explicit baseRef must not fall back to working-tree pdd.json');

  // Feature branch with a real Tier-0 error (broken dependency link) exits 1 under --diff
  execFileSync('git', ['checkout', '-q', '-b', 'feat/broken-tier0'], { cwd: repo, env: gitEnv });
  writeRepoFile(repo, 'prompts/broken.prompt.md', '# Broken\n\n## Dependencies\n- [Ghost](ghost.prompt.md)\n');

  const diffOut = sink(), diffErr = sink();
  const diffCode = await runAdaptiveAiLint(
    { cwd: repo, diff: 'main', provider: 'claude', json: true, env: { ...env, PDD_AI_LINT_NO_CACHE: '1' } },
    {
      stdout: diffOut,
      stderr: diffErr,
      runAgentProcess: async () => ({ code: 0, stdout: JSON.stringify({ result: JSON.stringify({ findings: [] }) }), stderr: '' }),
    },
  );
  assert.equal(diffCode, 1);
  const parsedDiff = JSON.parse(diffOut.text);
  assert.equal(parsedDiff.ok, false);
  assert.ok(parsedDiff.tier0_errors.some(e => e.includes('broken-dependency-link')));
});

test('ai-lint-engine: blind-review #3 — --diff selects changed owned code files (// Prompt: header and pdd-bindings.json) while ignoring unowned code files', async t => {
  const { repo, env } = makeTempRepo(t, 'pdd-ai-diff-owned-');
  writeRepoFile(repo, 'prompts/delivery.prompt.md', '# Delivery\n\nOwn `src/delivery.mjs` and `bin/pdd.mjs`. Deliver notifications.\n\n## Dependencies\n\nNone.\n');
  writeRepoFile(repo, 'src/delivery.mjs', '// Prompt: prompts/delivery.prompt.md\n\nexport const deliver = () => "v1";\n');
  writeRepoFile(repo, 'bin/pdd.mjs', '#!/usr/bin/env node\nconsole.log("v1");\n');
  writeRepoFile(repo, 'src/unowned.mjs', 'export const helper = () => 1;\n');
  writeRepoFile(repo, 'pdd-bindings.json', JSON.stringify({
    schema_version: 'pdd.bindings.v1',
    modules: [{ module: 'bin/pdd.mjs', prompt: 'prompts/delivery.prompt.md' }],
  }, null, 2));
  const gitEnv = initGitRepo(repo);

  execFileSync('git', ['checkout', '-q', '-b', 'feat/code-only'], { cwd: repo, env: gitEnv });
  writeRepoFile(repo, 'src/delivery.mjs', '// Prompt: prompts/delivery.prompt.md\n\nexport const deliver = () => "v2";\n');
  writeRepoFile(repo, 'bin/pdd.mjs', '#!/usr/bin/env node\nconsole.log("v2");\n');
  writeRepoFile(repo, 'src/unowned.mjs', 'export const helper = () => 2;\n');

  const out = sink(), err = sink();
  const code = await runAdaptiveAiLint(
    { cwd: repo, diff: 'main', emitPack: true, env: { ...env, PDD_AI_LINT_NO_CACHE: '1' } },
    { stdout: out, stderr: err },
  );
  assert.equal(code, 0, err.text);
  const pack = JSON.parse(out.text);
  assert.deepEqual(pack.targets.map(x => x.path), ['bin/pdd.mjs', 'src/delivery.mjs']);
  assert.ok(pack.manifest.outgoing_links.includes('prompts/delivery.prompt.md'));
  assert.ok(pack.checklists.includes('interfaces'));
});

test('ai-lint-engine: blind-review #4 & #5a — --ai-apply blocks malformed verifier/unverified cache poisoning, preserves candidate IDs, rejects stale verify_pack, and rejects cross_file === file on all checklists', async t => {
  const { repo, scratch, env } = makeTempRepo(t, 'pdd-ai-apply-hardening-');
  writeRepoFile(repo, 'prompts/app.prompt.md', '# App\n\nRule A: reject empty names.\nRule B: reject negative counts.\n\n## Dependencies\n\nNone.\n');
  initGitRepo(repo);

  // Polish #5a: cross_file === file is rejected on ALL checklists (not only interfaces)
  const sameFileTrace = verifyCandidateFindings({
    realRoot: repo,
    candidates: [{
      checklist: 'trace',
      severity: 'medium',
      file: 'prompts/app.prompt.md',
      line: 3,
      quote: 'Rule A: reject empty names.',
      cross_file: 'prompts/app.prompt.md',
      cross_file_line: 4,
      cross_file_quote: 'Rule B: reject negative counts.',
      message: 'Same file cross quote.',
      suggestion: 'Fix.',
    }],
  });
  assert.equal(sameFileTrace.quote_verified, 0);
  assert.equal(sameFileTrace.dropped[0].reason, 'same_cross_file');

  // Preserve IDs: if C1 is dropped on re-verification, C2 keeps id "C2" (never shifts to "C1"!)
  const preserved = verifyCandidateFindings({
    realRoot: repo,
    preserveIds: true,
    candidates: [
      { id: 'C1', checklist: 'contract', severity: 'high', file: 'prompts/app.prompt.md', line: 3, quote: 'NO LONGER ON DISK', message: 'Stale C1.', suggestion: 'Fix.' },
      { id: 'C2', checklist: 'contract', severity: 'high', file: 'prompts/app.prompt.md', line: 4, quote: 'Rule B: reject negative counts.', message: 'Real C2.', suggestion: 'Fix.' },
    ],
  });
  assert.equal(preserved.verified.length, 1);
  assert.equal(preserved.verified[0].id, 'C2');

  const twoValidFindings = [
    { id: 'C1', checklist: 'contract', severity: 'high', file: 'prompts/app.prompt.md', line: 3, quote: 'Rule A: reject empty names.', message: 'First issue.', suggestion: 'Fix A.' },
    { id: 'C2', checklist: 'contract', severity: 'medium', file: 'prompts/app.prompt.md', line: 4, quote: 'Rule B: reject negative counts.', message: 'Second issue.', suggestion: 'Fix B.' },
  ];

  // 4a. Unverified Pass-1 applied when verifier is required (adaptive mode, 2 >= verifyMin=2) MUST NOT poison cache!
  const unverifiedFile = join(scratch, 'unverified.json');
  writeFileSync(unverifiedFile, JSON.stringify({ findings: twoValidFindings }));
  const unvOut = sink();
  const unvCode = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/app.prompt.md'], applyPath: unverifiedFile, json: true, env },
    { stdout: unvOut, stderr: sink() },
  );
  assert.equal(unvCode, 0);
  const unvJson = JSON.parse(unvOut.text);
  assert.equal(unvJson.ai_status, 'ok');
  assert.equal(unvJson.funnel.verifier_ran, false);
  assert.equal(existsSync(join(repo, '.pdd', 'cache', 'lint', `${unvJson.cache_key}.json`)), false, 'unverified Pass-1 must NOT write verified cache');

  // 4b. Explicitly supplied malformed verifier payload -> ai_status: "incomplete" and NEVER cached!
  const malformedVerFile = join(scratch, 'malformed-ver.json');
  writeFileSync(malformedVerFile, JSON.stringify({ candidates: twoValidFindings, verifier: { decisions: [{ id: 'C1', verdict: 'not-a-verdict' }] } }));
  const malOut = sink();
  const malCode = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/app.prompt.md'], applyPath: malformedVerFile, json: true, env },
    { stdout: malOut, stderr: sink() },
  );
  assert.equal(malCode, 0);
  const malJson = JSON.parse(malOut.text);
  assert.equal(malJson.ai_status, 'incomplete');
  assert.match(malJson.ai_warning, /malformed verifier/i);
  assert.equal(existsSync(join(repo, '.pdd', 'cache', 'lint', `${malJson.cache_key}.json`)), false, 'malformed verifier must NOT cache');

  // 4c. Stale verify_pack.cache_key !== current cacheKey -> refused cleanly with exit 2 and zero cache write!
  const stalePackFile = join(scratch, 'stale-verify.json');
  writeFileSync(stalePackFile, JSON.stringify({
    verify_pack: {
      schema_version: 'pdd.ai-lint-verify-pack.v1',
      cache_key: '0'.repeat(64),
      candidates: twoValidFindings,
      funnel: { raw_candidates: 2, quote_verified: 2, quote_dropped: 0 },
    },
    verifier: { decisions: [{ id: 'C1', verdict: 'keep' }, { id: 'C2', verdict: 'keep' }] },
  }));
  const staleErr = sink();
  const staleCode = await runAdaptiveAiLint(
    { cwd: repo, words: ['prompts/app.prompt.md'], applyPath: stalePackFile, json: true, env },
    { stdout: sink(), stderr: staleErr },
  );
  assert.equal(staleCode, 2);
  assert.match(staleErr.text, /Stale verify_pack/);

  // 4d. Re-verifying candidates where C1 disappeared still applies C2's decision accurately (no C2 -> C1 shift!)
  const shiftFile = join(scratch, 'shift-check.json');
  writeFileSync(shiftFile, JSON.stringify({
    candidates: [
      { id: 'C1', checklist: 'contract', severity: 'high', file: 'prompts/app.prompt.md', line: 3, quote: 'REMOVED QUOTE', message: 'Gone.', suggestion: 'None.' },
      { id: 'C2', checklist: 'contract', severity: 'high', file: 'prompts/app.prompt.md', line: 4, quote: 'Rule B: reject negative counts.', message: 'Real C2.', suggestion: 'Fix B.' },
    ],
    verifier: {
      decisions: [
        { id: 'C1', verdict: 'drop', reason: 'C1 was weak.' },
        { id: 'C2', verdict: 'keep', reason: 'C2 is real.' },
      ],
    },
  }));
  const shiftOut = sink();
  assert.equal(await runAdaptiveAiLint({ cwd: repo, words: ['prompts/app.prompt.md'], applyPath: shiftFile, json: true, env }, { stdout: shiftOut, stderr: sink() }), 0);
  const shiftJson = JSON.parse(shiftOut.text);
  assert.equal(shiftJson.findings.length, 1);
  assert.equal(shiftJson.findings[0].message, 'Real C2.');
});

test('ai-lint-engine: native-ports typo-port and fake-port checks route to pdd lint --ai interfaces with both-side quote verification', async t => {
  const { cpSync } = await import('node:fs');
  const { fileURLToPath } = await import('node:url');
  const fixtureSrc = fileURLToPath(new URL('./fixtures/evidence/native-ports', import.meta.url));
  const dir = mkdtempSync(join(tmpdir(), 'pdd-ai-lint-native-ports-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  cpSync(fixtureSrc, dir, { recursive: true });
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: dir });
  execFileSync('git', ['config', 'user.name', 'Test'], { cwd: dir });
  execFileSync('git', ['config', 'user.email', 'test@example.com'], { cwd: dir });
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-qm', 'base'], { cwd: dir });

  // Inject both prose port-parity faults (typo port + nonexistent port) into native-only worker prompt.
  const workerPath = join(dir, 'prompts/worker.prompt.md');
  const origWorker = readFileSync(workerPath, 'utf8');
  const mutatedWorker = origWorker.replace(
    '- Bind `vault.read`, `vault.write`, and `audit.append` to the isolated worker runtime.',
    '- Wire `phantom_service.nonexistent_op` to the isolated worker runtime.\n- Bind `vault.raed_typo`, `vault.write`, and `audit.append` to the isolated worker runtime.',
  );
  assert.notEqual(mutatedWorker, origWorker);
  writeFileSync(workerPath, mutatedWorker, 'utf8');

  // Offline Tier-0 emitPack runs with 0 AI calls, reports 0 Tier-0 errors, activates interfaces, and includes both prompts.
  const makeLocalSink = () => { let text = ''; return { write(c) { text += String(c); }, get text() { return text; } }; };
  const packOut = makeLocalSink(), packErr = makeLocalSink();
  const packCode = await runAdaptiveAiLint(
    { cwd: dir, emitPack: true, json: true, env: { ...process.env, PDD_AI_LINT_NO_CACHE: '1' } },
    { stdout: packOut, stderr: packErr },
  );
  assert.equal(packCode, 0, packErr.text);
  const pack = JSON.parse(packOut.text);
  assert.equal(pack.schema_version, 'pdd.ai-lint-pack.v1');
  assert.deepEqual(pack.tier0_errors, []);
  assert.ok(pack.checklists.includes('interfaces'));
  assert.ok(pack.targets.some(x => x.path === 'prompts/worker.prompt.md' && x.native_only === true));
  assert.ok(pack.targets.some(x => x.path === 'prompts/vault.prompt.md'));
  assert.match(pack.prompt, /vault\.raed_typo/);
  assert.match(pack.prompt, /phantom_service\.nonexistent_op/);
  assert.match(pack.prompt, /vault\.read/);

  // Applying interfaces findings verifies both-side verbatim disk quotes across worker.prompt.md and vault.prompt.md.
  const applyPayload = join(dir, '.tmp-apply.json');
  writeFileSync(applyPayload, JSON.stringify({
    findings: [
      {
        checklist: 'interfaces',
        severity: 'high',
        file: 'prompts/worker.prompt.md',
        line: 13,
        quote: '- Bind `vault.raed_typo`, `vault.write`, and `audit.append` to the isolated worker runtime.',
        cross_file: 'prompts/vault.prompt.md',
        cross_file_line: 7,
        cross_file_quote: '- `vault.read`: read a stored entry by key and return `{ found, value }`.',
        message: 'Native-only adapter binds misspelled port vault.raed_typo instead of vault.read.',
        fix: 'Rename vault.raed_typo to vault.read in prompts/worker.prompt.md.',
      },
      {
        checklist: 'interfaces',
        severity: 'high',
        file: 'prompts/worker.prompt.md',
        line: 12,
        quote: '- Wire `phantom_service.nonexistent_op` to the isolated worker runtime.',
        cross_file: 'prompts/vault.prompt.md',
        cross_file_line: 5,
        cross_file_quote: '## Ports',
        message: 'Native-only adapter binds undeclared port phantom_service.nonexistent_op absent from linked vault.prompt.md.',
        fix: 'Remove phantom_service.nonexistent_op or declare it in a linked checkable prompt.',
      },
    ],
  }), 'utf8');
  const applyOut = makeLocalSink(), applyErr = makeLocalSink();
  const applyCode = await runAdaptiveAiLint(
    { cwd: dir, applyPath: applyPayload, mode: 'single', json: true, env: { ...process.env, PDD_AI_LINT_NO_CACHE: '1' } },
    { stdout: applyOut, stderr: applyErr },
  );
  assert.equal(applyCode, 0, applyErr.text);
  const applied = JSON.parse(applyOut.text);
  assert.equal(applied.funnel.quote_verified, 2);
  assert.equal(applied.funnel.quote_dropped, 0);
  assert.equal(applied.funnel.final_count, 2);
  assert.ok(applied.findings.every(f => f.checklist === 'interfaces' && f.cross_file === 'prompts/vault.prompt.md'));
});
