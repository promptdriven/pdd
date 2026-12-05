import test from 'node:test';
import assert from 'node:assert/strict';
import { cpSync, mkdirSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { lintSvgLayouts } from '../src/svg-layout.mjs';
import { lintRepoProject } from '../src/repo-hygiene-lint.mjs';
import { format, proseSha256, runCheck } from '../src/runtime-seam.mjs';
import { runPdd } from '../src/pdd-cli.mjs';
import { CommandInputError, parseArgv } from '../src/argument-parser.mjs';
import { fakeRuntime, harbor, portsFor, sink, temp, PLACE } from './helpers/runtime-fake.mjs';

const fixtures = join(import.meta.dirname, 'fixtures/svg-layout');
const SVG_NS = 'xmlns="http://www.w3.org/2000/svg"';
function drawing(t, prose = readFileSync(join(fixtures, 'game.prompt.md'), 'utf8'), svg) {
  const root = temp(t); cpSync(fixtures, root, { recursive: true });
  writeFileSync(join(root, 'game.prompt.md'), prose);
  if (svg !== undefined) writeFileSync(join(root, 'game.ui.svg'), svg);
  return { root, files: ['game.prompt.md', 'game.ui.svg'] };
}

test('valid linked .ui.svg drawing passes cleanly without prose control/label/region false positives', t => {
  assert.deepEqual(lintSvgLayouts(drawing(t)), []);
  const prose = '# UI\n\n## Appearance\n\n![drawing](game.ui.svg)\n';
  const svg = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 200 100"><g id="score"><text>SCORE</text></g></svg>';
  assert.deepEqual(lintSvgLayouts(drawing(t, prose, svg)), []);
});

test('lint reports hosted SVG allowlist refusals at the feature line', async t => {
  const cases = JSON.parse(readFileSync(join(fixtures, '../svg-appearance-cases.json'), 'utf8'));
  for (const { svg = '', declaration = '', feature, line } of cases) {
    await t.test(feature ?? 'valid SVG', t => {
      const source = `${declaration}<svg xmlns="http://www.w3.org/2000/svg">\n  ${svg}\n</svg>\n`;
      const setup = drawing(t, '# Game\n\n## Appearance\n\n![Drawing](game.ui.svg)', source);
      const { findings } = lintRepoProject(setup);
      if (feature === undefined) {
        assert.deepEqual(findings, []);
      } else {
        assert.equal(findings.length, 1);
        assert.equal(findings[0].severity, 'error');
        assert.equal(findings[0].code, 'svg-unsafe-content');
        assert.equal(findings[0].path, 'game.ui.svg');
        assert.equal(findings[0].line, line);
        assert.match(findings[0].message, new RegExp(`\\b${feature}\\b`));
      }
    });
  }
});

test('lint skips SVG link-style advice and still checks the drawing', t => {
  const prose = '# Layout\n\n## Appearance\n\n[Drawing](game.ui.svg)\n';
  const setup = drawing(t, prose, `<svg ${SVG_NS} viewBox="0 0 100 100"/>`);
  assert.deepEqual(lintRepoProject(setup).findings, []);
  writeFileSync(join(setup.root, 'game.ui.svg'), '<svg><script/></svg>');
  assert.deepEqual(lintRepoProject(setup).findings.map(finding => finding.code), ['svg-unsafe-content']);
});

test('reference links deduplicate and prompt selection scopes cleanly', t => {
  const prose = '# Appearance\n\n![layout][start]\n[Same](game.ui.svg#screen)\n[start]: game.ui.svg\n[External](https://example.test/no.ui.svg)';
  const setup = drawing(t, prose, '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 0 100"></svg>');
  const once = lintSvgLayouts(setup);
  assert.equal(once.length, 1);
  assert.equal(new Set(once).size, once.length);
  assert.deepEqual(lintSvgLayouts({ ...setup, promptPaths: [] }), []);
  assert.deepEqual(lintSvgLayouts({ ...setup, files: ['game.prompt.md', 'game.prompt.md'] }), once);
});

test('missing, escaping, symlink, bad viewBox, and malformed/unsafe drawings produce warnings', t => {
  for (const svg of [
    '<svg><text>broken</svg>',
    '<svg><text>&unknown;</text></svg>',
    '<svg><script>alert(1)</script></svg>',
    '<svg viewBox="0 0 0 100"><text>zero</text></svg>',
    '<svg viewBox="0 0 3 55000000000"><text>extreme</text></svg>',
  ]) {
    const result = lintSvgLayouts(drawing(t, '![drawing](game.ui.svg)', svg));
    assert.equal(result.length, 1, svg);
    assert.match(result[0], /(?:drawing|viewBox):/);
  }
  const setup = drawing(t, '![drawing](game.ui.svg)');
  rmSync(join(setup.root, 'game.ui.svg'));
  assert.match(lintSvgLayouts(setup)[0], /game.ui.svg: drawing:/);
  symlinkSync(join(fixtures, 'game.ui.svg'), join(setup.root, 'game.ui.svg'));
  assert.match(lintSvgLayouts(setup)[0], /symlink/);
  writeFileSync(join(setup.root, 'game.prompt.md'), '![drawing](../escape.ui.svg)');
  assert.match(lintSvgLayouts(setup)[0], /escapes repository/);
});

test('SVG stylesheets with complex CSS selectors and shortcut reference links pass without false positives', t => {
  const setup = drawing(t, '![view]\n[view]: game.ui.svg\nVisible', `<svg ${SVG_NS} viewBox="0 0 200 100"><style>.hidden { display:none } g .card > rect { fill: #fff }</style><text class="hidden">SECRET</text><text>Visible</text></svg>`);
  assert.deepEqual(lintSvgLayouts(setup), []);
});

test('local fragment paint resources accept CSS quotes while external resources warn', t => {
  for (const resource of ['url(#paint)', "url('#paint')", 'url(&quot;#paint&quot;)']) {
    const source = `<svg ${SVG_NS} viewBox="0 0 200 100"><defs><linearGradient id="paint"><stop stop-color="red"/></linearGradient></defs><rect fill="${resource}"/></svg>`;
    const setup = drawing(t, '![drawing](game.ui.svg)', source);
    assert.deepEqual(lintSvgLayouts(setup), [], resource);
    writeFileSync(join(setup.root, 'game.ui.svg'), source.replace('#paint', 'https://example.test/paint.svg#paint'));
    assert.match(lintSvgLayouts(setup)[0], /external SVG resources/);
  }
});

test('public local lint includes no-interface/no-test Git-visible prompts with zero interface-missing problems, no auth/network', async t => {
  const setup = harbor(t, repo => {
    mkdirSync(join(repo, 'views'));
    writeFileSync(join(repo, 'views/game.ui.svg'), '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 0 100"></svg>');
    writeFileSync(join(repo, 'views/game.prompt.md'), '![Layout](game.ui.svg)');
  });
  const stdout = sink(), stderr = sink();
  const env = { HOME: setup.home, PDD_RUNTIME_URL: 'invalid', PDD_STATE_DIR: setup.state };
  assert.equal(await runPdd(['lint', '--local', '--json'], { cwd: setup.repo, env, stdout, stderr }), 0, stderr.text);
  const result = JSON.parse(stdout.text);
  assert.equal(result.exit_code, 0);
  assert.deepEqual(result.problems, []);
  assert.ok(result.warnings.some(warning => warning.includes('views/game.prompt.md') && warning.includes('viewBox')));
  assert.match(result.summary_line, /Lint OK:/);
  const p = portsFor(env, { gh: () => assert.fail('No auth'), fetch: () => assert.fail('No network') }).ports;
  assert.equal(await runCheck({ cwd: setup.repo, words: ['no-such-story'], options: { '--lint': true, '--local': true } }, p), 2);
  assert.match(p.stderr.text, /Unknown story/);
});

test('Story local lint follows selected dependency closure and omits unrelated prompts', async t => {
  const setup = harbor(t, repo => {
    writeFileSync(join(repo, 'prompts/game.ui.svg'), '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 -10 100"></svg>');
    const updated = `${readFileSync(join(repo, PLACE), 'utf8')}\n![Layout](game.ui.svg)`;
    writeFileSync(join(repo, PLACE), format.setInterfaceStatus(updated, { status: 'approved', prose_sha256: proseSha256(updated) }));
    writeFileSync(join(repo, 'prompts/unrelated.prompt.md'), '![Layout](missing.ui.svg)');
  });
  const p = portsFor({ PDD_RUNTIME_URL: 'invalid', PDD_STATE_DIR: setup.state }, { gh: () => assert.fail('No auth'), fetch: () => assert.fail('No network') }).ports;
  assert.equal(await runCheck({ cwd: setup.repo, words: ['place-order'], options: { '--lint': true, '--local': true, '--json': true } }, p), 0, p.stderr.text);
  const result = JSON.parse(p.stdout.text);
  assert.ok(result.warnings.some(warning => warning.includes(PLACE)));
  assert.ok(!result.warnings.some(warning => warning.includes('unrelated')));
});

test('hosted lint merges advisory warnings before authentication and preserves one complete-lint request', async t => {
  const setup = harbor(t, repo => {
    writeFileSync(join(repo, 'prompts/game.ui.svg'), '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 0 100"></svg>');
    writeFileSync(join(repo, PLACE), `${readFileSync(join(repo, PLACE), 'utf8')}\n![Layout](game.ui.svg)`);
  });
  const fake = await fakeRuntime(t, (entry, f) => ({ status: 200, json: f.lint(entry.request.requestId) }));
  const p = portsFor({ HOME: setup.home, PDD_STATE_DIR: setup.state, PDD_RUNTIME_URL: fake.origin }).ports;
  const auth = p.gh; p.gh = args => { if (args[0] === 'auth') assert.match(p.stderr.text, /svg-invalid-viewbox|viewBox/); return auth(args); };
  assert.equal(await runCheck({ cwd: setup.repo, options: { '--lint': true } }, p), 0, p.stderr.text);
  assert.equal(fake.posts.length, 1); assert.equal(fake.posts[0].command, 'lint'); assert.equal(fake.posts[0].request.complete, true);
  const jsonPorts = portsFor({ HOME: setup.home, PDD_STATE_DIR: setup.state, PDD_RUNTIME_URL: fake.origin }).ports;
  assert.equal(await runCheck({ cwd: setup.repo, options: { '--lint': true, '--json': true } }, jsonPorts), 0);
  assert.ok(JSON.parse(jsonPorts.stdout.text).warnings.some(warning => warning.includes('viewBox')));
});

test('CLI rejects local/screen combinations before auth, browser and runtime effects', async t => {
  const cwd = temp(t);
  for (const argv of [ ['test','--local'], ['test','--lint','--local','--details'], ['test','--screen','http://example.test','--drawing','a.ui.svg','--lint'], ['test','--screen','http://example.test','--drawing','a.ui.svg','--look','--lint'] ]) {
    assert.throws(() => parseArgv(argv), CommandInputError, JSON.stringify(argv));
  }
  for (const argv of [ ['test','--drawing','a.ui.svg'], ['test','--screen','http://example.test'], ['test','--look'], ['test','--journeys','--look'], ['test','--screen','http://example.test','--look'], ['test','--drawing','a.ui.svg','--look'], ['test','--screen','http://example.test','--drawing','a.ui.svg','story'], ['test','--screen','http://example.test','--drawing','a.ui.svg','--look','story'] ]) {
    const plan = parseArgv(argv), p = portsFor({ PDD_RUNTIME_URL: 'invalid' }, { gh: () => assert.fail('No auth'), fetch: () => assert.fail('No network'), screenBrowser: () => assert.fail('No browser') }).ports;
    assert.equal(await runCheck({ cwd, words: [...plan.operands], options: { ...plan.options } }, p), 2, JSON.stringify(argv));
    assert.equal(p.stdout.text, '');
  }
});

test('SVG raster data URIs pass and exported DOCTYPE declarations are refused', t => {
  const inkscapeSvg = [
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 420 220">',
    '  <image href="data:image/png;base64,iVBORw0KGgo=" width="16" height="16"/>',
    '  <rect width="420" height="220" fill="#0f172a"/>',
    '</svg>',
  ].join('\n');
  assert.deepEqual(lintSvgLayouts(drawing(t, '![drawing](game.ui.svg)', inkscapeSvg)), []);
  const doctype = '<!DOCTYPE svg PUBLIC "-//W3C//DTD SVG 1.1//EN" "http://www.w3.org/Graphics/SVG/1.1/DTD/svg11.dtd">';
  assert.match(lintSvgLayouts(drawing(t, '![drawing](game.ui.svg)', `${doctype}\n${inkscapeSvg}`))[0], /DOCTYPE/);

  const entitySvg = '<!DOCTYPE svg [<!ENTITY x "boom">]><svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100"><text>&x;</text></svg>';
  const entityReport = lintRepoProject(drawing(t, '# UI\n\n![drawing](game.ui.svg)\n', entitySvg));
  assert.equal(entityReport.ok, false);
  assert.ok(entityReport.findings.some(f => f.code === 'svg-unsafe-content' && f.severity === 'error'));
});

test('lint ignores valid comments without reconstructing markup and warns on malformed comments', t => {
  const prose = '![drawing](game.ui.svg)\nVisible\n<!-- Missing -->';
  assert.deepEqual(lintSvgLayouts(drawing(t, prose, `<svg ${SVG_NS} viewBox="0 0 100 50"><!-- <script>unsafe only as active markup</script> --><text>Visible</text></svg>`)), []);
  assert.deepEqual(lintSvgLayouts(drawing(t, '<!-- ![ignored](missing.ui.svg) -->\n' + prose, `<svg ${SVG_NS} viewBox="0 0 100 50"><text>Visible</text></svg>`)), []);
  const boundary = lintSvgLayouts(drawing(t, prose, `<svg ${SVG_NS}><scr<!-- harmless -->ipt/></svg>`));
  assert.match(boundary[0], /malformed|unsafe/);
  for (const comment of ['<!--outer<!-- nested -->', '<!-- unterminated', '<!-- bad -- content -->', '<!-- trailing --->']) {
    const badDrawing = lintSvgLayouts(drawing(t, prose, `<svg>${comment}<text>Visible</text></svg>`));
    assert.equal(badDrawing.length, 1); assert.match(badDrawing[0], /drawing:.*comment|drawing:.*malformed/i);
    const badPrompt = lintSvgLayouts(drawing(t, `${prose}\n${comment}`, `<svg ${SVG_NS} viewBox="0 0 100 50"><text>Visible</text></svg>`));
    assert.equal(badPrompt.length, 1); assert.match(badPrompt[0], /source:.*comment/i);
  }
  const literal = lintSvgLayouts(drawing(t, '![drawing](game.ui.svg)\n<script>', `<svg ${SVG_NS} viewBox="0 0 100 50"><text><![CDATA[<script>]]></text></svg>`));
  assert.deepEqual(literal, []);
  const active = lintSvgLayouts(drawing(t, prose, `<svg ${SVG_NS}><!-- harmless --><script>alert(1)</script></svg>`));
  assert.match(active[0], /unsafe/);
});

test('realistic .ui.svg mockups and 35-line CSS design-token fences pass offline lint while negative controls still fail/warn', t => {
  const root = temp(t);
  mkdirSync(join(root, 'prompts/views'), { recursive: true });
  mkdirSync(join(root, 'src'), { recursive: true });

  const cssTokens = [
    ':root {',
    '  --surface: #0b1120;',
    '  --surface-raised: #111827;',
    '  --surface-subtle: #1e293b;',
    '  --ink: #f8fafc;',
    '  --ink-muted: #94a3b8;',
    '  --accent: #38bdf8;',
    '  --accent-strong: #0284c7;',
    '  --accent-ink: #082f49;',
    '  --border: #334155;',
    '  --border-strong: #475569;',
    '  --positive: #10b981;',
    '  --positive-bg: #064e3b;',
    '  --negative: #f43f5e;',
    '  --negative-bg: #4c0519;',
    '  --warning: #f59e0b;',
    '  --focus-ring: #7dd3fc;',
    '  --font-sans: system-ui, -apple-system, sans-serif;',
    '  --font-mono: ui-monospace, SFMono-Regular, monospace;',
    '  --text-base: 16px;',
    '  --text-sm: 14px;',
    '  --text-lg: 20px;',
    '  --text-xl: 28px;',
    '  --leading-body: 1.5;',
    '  --radius-sm: 6px;',
    '  --radius-md: 12px;',
    '  --radius-pill: 999px;',
    '  --space-1: 4px;',
    '  --space-2: 8px;',
    '  --space-3: 12px;',
    '  --space-4: 16px;',
    '  --space-5: 24px;',
    '  --space-6: 32px;',
    '  --max-width: 1120px;',
    '}',
  ];
  assert.equal(cssTokens.length, 35);

  const validPrompt = [
    '# PaperHands portfolio',
    '',
    'Multi-view simulated stock portfolio screen with Portfolio, Market, and Activity views.',
    '',
    '## Appearance',
    '',
    '![Portfolio wide mockup](views/portfolio__wide.ui.svg)',
    '',
    'Illustrative relational mockup with design tokens:',
    '',
    '```css',
    ...cssTokens,
    '```',
    '',
    '## Operations',
    '',
    '- `render({ state }) -> { state, html }`',
    '- `handle_event({ state, event }) -> { state, html }`',
    '',
    '## Dependencies',
    '',
    'None.',
  ].join('\n') + '\n';

  const realisticSvg = [
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 540">',
    '  <title>PaperHands portfolio</title>',
    '  <desc>Illustrative relational mockup with realistic sample values and chart axes.</desc>',
    '  <rect width="960" height="540" fill="#0b1120"/>',
    '  <g id="kpi-strip">',
    '    <rect x="24" y="24" width="280" height="96" rx="12" fill="#111827" stroke="#334155"/>',
    '    <text x="40" y="64" fill="#f8fafc">$12,450.80</text>',
    '    <text x="40" y="96" fill="#f43f5e">−1.46%</text>',
    '  </g>',
    '  <g id="holdings-list">',
    '    <text x="40" y="156" fill="#f8fafc">AAPL</text>',
    '    <text x="140" y="156" fill="#94a3b8">Jan 31</text>',
    '    <text x="260" y="156" fill="#10b981">NVDA +3.82%</text>',
    '  </g>',
    '  <g id="equity-chart">',
    '    <line x1="40" y1="460" x2="900" y2="460" stroke="#334155" stroke-width="1"/>',
    '    <line x1="40" y1="220" x2="40" y2="460" stroke="#334155" stroke-width="1"/>',
    '    <path d="M 40 420 L 280 370 L 560 320 L 900 250" fill="none" stroke="#10b981" stroke-width="2.5"/>',
    '  </g>',
    '</svg>',
  ].join('\n') + '\n';

  const smallOwnedCode = '// Prompt: prompts/portfolio.prompt.md\n\nexport const appTitle = "PaperHands";\n';
  writeFileSync(join(root, 'prompts/portfolio.prompt.md'), validPrompt);
  writeFileSync(join(root, 'prompts/views/portfolio__wide.ui.svg'), realisticSvg);
  writeFileSync(join(root, 'src/portfolio-screen.mjs'), smallOwnedCode);

  const pairedFiles = ['prompts/portfolio.prompt.md', 'prompts/views/portfolio__wide.ui.svg', 'src/portfolio-screen.mjs'];
  const standaloneFiles = ['prompts/portfolio.prompt.md', 'prompts/views/portfolio__wide.ui.svg'];

  assert.deepEqual(lintSvgLayouts({ root, files: pairedFiles }), []);
  for (const files of [pairedFiles, standaloneFiles]) {
    const report = lintRepoProject({ root, files });
    assert.equal(report.ok, true, JSON.stringify(report.findings));
    assert.deepEqual(report.errors, []);
    assert.deepEqual(report.warnings, []);
    assert.deepEqual(report.findings, []);
  }

  writeFileSync(join(root, 'prompts/portfolio.prompt.md'), validPrompt.replace('```\n\n## Operations', '\n## Operations'));
  const unclosedFenceReport = lintRepoProject({ root, files: pairedFiles });
  assert.equal(unclosedFenceReport.ok, false);
  assert.ok(
    unclosedFenceReport.findings.some(f => f.path === 'prompts/portfolio.prompt.md' && f.code === 'truncated-markdown-fence' && f.severity === 'error'),
    JSON.stringify(unclosedFenceReport.findings),
  );
  writeFileSync(join(root, 'prompts/portfolio.prompt.md'), validPrompt);

  writeFileSync(
    join(root, 'prompts/views/portfolio__wide.ui.svg'),
    realisticSvg.replace('fill="#0b1120"', 'fill="url(https://example.test/bg.svg#p)"'),
  );
  const externalUrlWarnings = lintSvgLayouts({ root, files: pairedFiles });
  assert.equal(externalUrlWarnings.length, 1);
  assert.match(externalUrlWarnings[0], /external SVG resources/);

  writeFileSync(
    join(root, 'prompts/views/portfolio__wide.ui.svg'),
    realisticSvg.replace('viewBox="0 0 960 540"', 'viewBox="0 0 0 100"'),
  );
  const badViewBoxWarnings = lintSvgLayouts({ root, files: pairedFiles });
  assert.equal(badViewBoxWarnings.length, 1);
  assert.match(badViewBoxWarnings[0], /viewBox:.*positive/i);

  // CDATA inside <style> must not bypass @import / external url() checks; unclosed CDATA must fail closed.
  writeFileSync(
    join(root, 'prompts/views/portfolio__wide.ui.svg'),
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 540"><style><![CDATA[@import url("https://evil.example/x.css");]]></style><rect width="10" height="10"/></svg>\n',
  );
  assert.match(lintSvgLayouts({ root, files: pairedFiles }).join('\n'), /external SVG stylesheet resources/i);

  writeFileSync(
    join(root, 'prompts/views/portfolio__wide.ui.svg'),
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 540"><![CDATA[unterminated>text</svg>\n',
  );
  assert.match(lintSvgLayouts({ root, files: pairedFiles }).join('\n'), /unterminated CDATA/i);
});
