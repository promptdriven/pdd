import test from 'node:test';
import assert from 'node:assert/strict';
import { createServer } from 'node:http';
import { accessSync, chmodSync, constants, copyFileSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { compareScreen, formatScreenComparison } from '../src/screen-compare.mjs';
import { runCheck } from '../src/runtime-seam.mjs';
import { runPdd } from '../src/pdd-cli.mjs';
import { sink, temp } from './helpers/runtime-fake.mjs';

const fixture = join(import.meta.dirname, 'fixtures/svg-layout/game.ui.svg');
const svg = readFileSync(fixture, 'utf8');
const chrome = [process.env.PDD_CHROME_PATH, '/usr/local/bin/chromium', '/usr/bin/google-chrome', '/usr/bin/chromium', '/usr/bin/chromium-browser', '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome'].find(path => { try { if (path) { accessSync(path, constants.X_OK); return true; } } catch { /* unavailable */ } return false; });
const point = (kind, value, node, x, y, extra = {}) => ({ kind, value, node, box: { x, y, width: 10, height: 10 }, visible: true, ancestors: [], region: null, ...extra });
function setup(t, source = svg) { const cwd = temp(t); writeFileSync(join(cwd, 'screen.ui.svg'), source); return { cwd, drawingPath: 'screen.ui.svg', url: 'http://example.test/' }; }

test('public CLI keeps required labels inside their matched regions', { skip: !chrome, timeout: 120000 }, async t => {
  const owned = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><g id="box"><rect x="20" y="20" width="100" height="80" fill="silver"/><text x="30" y="60">READY</text></g></svg>';
  const global = owned.replace('<text x="30" y="60">READY</text></g>', '</g><text x="30" y="60">READY</text>');
  const input = setup(t, owned);
  let page = '';
  const server = createServer((_, res) => { res.writeHead(200, { 'content-type': 'text/html' }); res.end(page); });
  await new Promise(done => server.listen(0, '127.0.0.1', done));
  t.after(() => new Promise(done => { server.closeAllConnections(); server.close(done); }));
  const url = `http://127.0.0.1:${server.address().port}/`;
  for (const [name, drawing, markup, expectedCode, expectedStatus] of [
    ['outside-only', owned, '<section id="box"></section><span class="label">READY</span>', 1, 'missing'],
    ['nested-owned', owned, '<section id="box"><span class="nested">READY</span></section>', 0, 'pass'],
    ['self-owned', owned, '<section id="box">READY</section>', 0, 'pass'],
    ['hidden-owned with visible outside copy', owned, '<section id="box"><span hidden>READY</span></section><span class="label">READY</span>', 1, 'hidden'],
    ['global-unowned', global, '<section id="box"></section><span class="label">READY</span>', 0, 'pass'],
  ]) await t.test(name, async () => {
    writeFileSync(join(input.cwd, input.drawingPath), drawing);
    page = '<!doctype html><style>body{margin:0;font:16px serif}#box{position:absolute;left:20px;top:20px;width:100px;height:80px;background:silver;line-height:80px}.label{position:absolute;left:30px;top:46px}.nested{position:absolute;left:10px;top:26px;line-height:normal}</style>' + markup;
    const stdout = sink(), stderr = sink();
    const code = await runPdd(['test', '--screen', url, '--drawing', input.drawingPath, '--json'], {
      cwd: input.cwd, env: { ...process.env, PDD_CHROME_PATH: chrome, PDD_RUNTIME_URL: 'invalid-offline', PDD_STATE_DIR: input.cwd }, stdout, stderr,
      gh: () => assert.fail('screen comparison must not authenticate'), fetch: () => assert.fail('screen comparison must not call the runtime'),
    });
    assert.equal(code, expectedCode, stderr.text || stdout.text);
    assert.equal(stderr.text, '');
    const report = JSON.parse(stdout.text);
    assert.equal(report.exit_code, expectedCode);
    assert.equal(report.passed, expectedCode === 0);
    assert.equal(report.rows.length, 2);
    assert.equal(report.rows.find(row => row.part === '#box').status, 'pass');
    assert.equal(report.rows.find(row => row.part === '“READY”').status, expectedStatus);
  });
});

test('parts compare consumes repeated text, enforces ids/content, visibility, region, order and exact case', async t => {
  const input = setup(t);
  const reference = [point('id', 'score', 1, 20, 20), point('text', 'SCORE', 2, 20, 20, { region: 'score', ancestors: [1] }), point('text', '2', 3, 20, 100), point('text', '2', 4, 70, 100), point('text', 'READY', 5, 20, 200)];
  const compare = actual => compareScreen(input, { browser: async () => ({ viewport: { width: 400, height: 400 }, reference, actual }) });
  assert.equal((await compare(structuredClone(reference))).passed, true);
  const missing = await compare(reference.slice(0, 3));
  assert.equal(missing.rows[3].status, 'missing'); assert.equal(missing.rows[4].status, 'missing');
  const hidden = structuredClone(reference); hidden[0].visible = false; hidden[4].visible = false;
  assert.equal((await compare(hidden)).rows[4].status, 'hidden');
  const moved = structuredClone(reference); moved[0].box.x += 61;
  assert.equal((await compare(moved)).rows[0].status, 'region');
  const swapped = structuredClone(reference); swapped[2].box.x = 70; swapped[3].box.x = 20;
  // Identical labels can map to nearest identical occurrences; use named ids to
  // demonstrate a true inversion that remains within the region tolerance.
  const orderedRef = [point('id', 'a', 1, 20, 100), point('id', 'b', 2, 50, 100)];
  const orderedActual = [point('id', 'a', 3, 50, 100), point('id', 'b', 4, 20, 100)];
  const order = await compareScreen(input, { browser: async () => ({ viewport: { width: 400, height: 400 }, reference: orderedRef, actual: orderedActual }) });
  assert.ok(order.rows.every(row => row.status === 'order'));
  const differentContent = reference.filter(part => part.kind === 'id');
  assert.equal((await compare(differentContent)).rows[1].status, 'missing');
  const lowerCase = structuredClone(reference); lowerCase[1].value = 'score';
  assert.equal((await compare(lowerCase)).rows[1].status, 'missing');
  const duplicate = [...reference, point('id', 'score', 100, 20, 20)];
  assert.match((await compare(duplicate)).rows[0].actual, /duplicate/);
});

test('matched ID size uses viewport tolerance and text uses centers', async t => {
  const input = setup(t);
  const viewport = { width: 390, height: 844 };
  for (const kind of ['id', 'text']) {
    const part = (width, height) => point(kind, 'header', 1, 0, 0, { box: { x: 0, y: 0, width, height } });
    for (const [width, height, oversized] of [
      [390, 264, true], [390, 44, false], [370, 54, false], [331.5, 44, false], [331, 44, true],
    ]) {
      const report = await compareScreen(input, {
        browser: async () => ({ viewport, reference: [part(390, 44)], actual: [part(width, height)] }),
      });
      assert.equal(report.rows[0].status, kind === 'id' && oversized ? 'region' : 'pass', `${kind} ${width}×${height}`);
    }
  }
});

test('labels prefer their matched enclosing region and Markdown escapes untrusted content', async t => {
  const input = setup(t), reference = [point('id', 'box', 1, 20, 20), point('text', '2', 2, 20, 20, { region: 'box', ancestors: [1] })];
  const actual = [point('id', 'box', 10, 20, 20), point('text', '2', 11, 20, 20), point('text', '2', 12, 100, 20, { ancestors: [10] })];
  const report = await compareScreen(input, { browser: async () => ({ viewport: { width: 400, height: 400 }, reference, actual }) });
  assert.equal(report.rows[1].status, 'region', 'outside label cannot satisfy the owned region');
  report.rows[0].part = 'a|b\nrow';
  assert.match(formatScreenComparison(report), /a\\\|b row/);
  assert.match(formatScreenComparison(report), /Screen vs drawing: FAIL/);
});

test('bad input is rejected without browser work; execution failure never returns a passing report', async t => {
  const input = setup(t), never = { browser: () => assert.fail('invalid input must not launch') };
  for (const url of ['file:///tmp/page', 'http://user:password@example.test/', 'not a URL']) await assert.rejects(compareScreen({ ...input, url }, never), error => error.exitCode === 2);
  for (const drawingPath of ['missing.ui.svg', 'image.svg']) await assert.rejects(compareScreen({ ...input, drawingPath }, never), error => error.exitCode === 2);
  const unsafe = setup(t, '<svg xmlns="http://www.w3.org/2000/svg"><script>alert(1)</script></svg>');
  await assert.rejects(compareScreen(unsafe, never), /unsafe/);
  await assert.rejects(compareScreen(input, { browser: async () => ({ viewport: { width: 400, height: 400 }, reference: [], actual: [] }) }), /no valid reference/);
  const stdout = sink(), stderr = sink();
  assert.equal(await runCheck({ cwd: input.cwd, options: { '--screen': input.url, '--drawing': input.drawingPath, '--json': true } }, { env: { PDD_CHROME_PATH: '/no-installed-chrome' }, stdout, stderr, gh: () => assert.fail('No auth'), fetch: () => assert.fail('No runtime') }), 5);
  assert.equal(stdout.text, ''); assert.match(stderr.text, /PDD_CHROME_PATH/);
});

test('installed browser renders reference transforms/entities/repeated numbers and rejects real screen differences', { skip: !chrome, timeout: 120000 }, async t => {
  const input = setup(t), profileEnv = { ...process.env, PDD_CHROME_PATH: chrome };
  let page = `<!doctype html><style>body{margin:0}</style>${svg}`, status = 200;
  const server = createServer((_, res) => { res.writeHead(status, { 'content-type': 'text/html' }); res.end(page); });
  await new Promise(done => server.listen(0, '127.0.0.1', done)); t.after(() => new Promise(done => { server.closeAllConnections(); server.close(done); }));
  input.url = `http://127.0.0.1:${server.address().port}/`;
  const compare = () => compareScreen({ ...input, chromePath: chrome }, { env: profileEnv });
  const pass = await compare(); assert.equal(pass.passed, true, JSON.stringify(pass.rows));
  assert.deepEqual(pass.viewport, { width: 400, height: 400 });
  assert.equal(pass.rows.filter(row => row.part === '“2”').length, 2);
  assert.equal(pass.rows.find(row => row.part === '#seed').expected, 'visible at (80, 133)');
  assert.ok(!pass.rows.some(row => /HIDDEN|CONTEXT|#title|surroundings/.test(row.part)));
  await t.test('ordinary HTML/form controls satisfy the visible SVG parts', async () => {
    page = '<!doctype html><style>body{margin:0}section,span,input{position:absolute}section{width:120px;height:65px}input{width:50px;height:20px;border:0;padding:0}span{font:16px serif}#score{left:250px;top:20px}#seed{left:20px;top:100px}#status{left:20px;top:280px;width:350px;height:45px}</style><section id="score"><span style="left:10px;top:8px">SCORE</span><input style="left:10px;top:30px" value="0"></section><section id="seed"><span style="left:10px;top:8px">SEED</span><input style="left:10px;top:30px" value="42"></section><span style="left:40px;top:205px">2</span><span style="left:120px;top:205px">2</span><section id="status"><span style="left:10px;top:13px">READY</span></section>';
    const report = await compare(); assert.equal(report.passed, true, JSON.stringify(report.rows));
  });
  await t.test('score/seed ids and READY remain required despite unrelated data words', async () => {
    page = '<!doctype html><p>score 0 seed 42</p>';
    const report = await compare(); assert.equal(report.passed, false);
    for (const part of ['#score', '#seed', '“READY”']) assert.equal(report.rows.find(row => row.part === part).status, 'missing');
  });
  await t.test('hidden/offscreen ids/text and repeated occurrences cannot pass', async () => {
    page = `<!doctype html><style>body{margin:0}#score{display:none}#seed{transform:translateX(900px)}</style>${svg.replace('<text x="120" y="220">2</text>', '')}`;
    const report = await compare(); assert.equal(report.rows.find(row => row.part === '#score').status, 'hidden'); assert.equal(report.rows.find(row => row.part === '#seed').status, 'hidden');
    assert.equal(report.rows.filter(row => row.part === '“2”' && row.status === 'missing').length, 1);
  });
  await t.test('transparent text cannot satisfy the visible label', async () => {
    page = `<!doctype html><style>body{margin:0}#status text{fill:transparent}</style>${svg}`;
    const report = await compare(); assert.equal(report.rows.find(row => row.part === '“READY”').status, 'hidden');
  });
  await t.test('applied clipping cannot silently pass required text on either side', async t => {
    t.after(() => writeFileSync(join(input.cwd, input.drawingPath), svg));
    page = `<!doctype html><style>body{margin:0}#status text{clip-path:inset(100%)}</style>${svg}`;
    await assert.rejects(compare(), /unsupported.*clip|clip.*unsupported/i);
    const clipped = svg.replace('<text x="10" y="28">READY', '<text style="clip-path:inset(100%)" x="10" y="28">READY');
    assert.notEqual(clipped, svg);
    writeFileSync(join(input.cwd, input.drawingPath), clipped); page = `<!doctype html><style>body{margin:0}</style>${svg}`;
    await assert.rejects(compare(), /unsupported.*clip|clip.*unsupported/i);
    writeFileSync(join(input.cwd, input.drawingPath), svg);
  });
  await t.test('transparent primitive ids fail while transparent structural regions with painted descendants pass', async t => {
    t.after(() => writeFileSync(join(input.cwd, input.drawingPath), svg));
    const special = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><g id="region" fill="transparent"><rect id="box" x="20" y="20" width="120" height="80" fill="red"/><text x="20" y="160" fill="black">READY</text></g></svg>';
    writeFileSync(join(input.cwd, input.drawingPath), special); page = `<!doctype html><style>body{margin:0}</style>${special}`;
    assert.equal((await compare()).passed, true);
    page = `<!doctype html><style>body{margin:0}#box{fill:transparent;stroke:none}</style>${special}`;
    const report = await compare(); assert.equal(report.passed, false); assert.equal(report.rows.find(row => row.part === '#box').status, 'hidden');
    writeFileSync(join(input.cwd, input.drawingPath), special.replace('fill="red"', 'fill="transparent"'));
    const excluded = await compare(); assert.ok(!excluded.rows.some(row => row.part === '#box')); assert.equal(excluded.passed, true);
    writeFileSync(join(input.cwd, input.drawingPath), svg);
  });
  await t.test('empty transparent HTML box cannot satisfy a painted id; visible structural children can', async t => {
    t.after(() => writeFileSync(join(input.cwd, input.drawingPath), svg));
    const special = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><rect id="box" x="20" y="20" width="120" height="80"/><text x="20" y="160">READY</text></svg>';
    writeFileSync(join(input.cwd, input.drawingPath), special);
    const html = content => `<!doctype html><style>body{margin:0}#box{position:absolute;left:20px;top:20px;width:120px;height:80px}#label{position:absolute;left:20px;top:145px}</style><div id="box">${content}</div><span id="label">READY</span>`;
    page = html('');
    const hidden = await compare(); assert.equal(hidden.passed, false); assert.equal(hidden.rows.find(row => row.part === '#box').status, 'hidden'); assert.equal(hidden.rows.find(row => row.part === '“READY”').status, 'pass');
    page = html('<span>Visible child</span>');
    const visible = await compare(); assert.equal(visible.passed, true, JSON.stringify(visible.rows));
    page = html('<span style="opacity:0">Invisible child</span>');
    assert.equal((await compare()).rows.find(row => row.part === '#box').status, 'hidden');
  });
  await t.test('visible text joins around hidden descendants without hidden words or wrong geometry', async t => {
    t.after(() => writeFileSync(join(input.cwd, input.drawingPath), svg));
    for (const content of ['Visible<tspan style="display:none">SECRET</tspan>', 'Vis<tspan style="display:none">SECRET</tspan>ible', 'Vis<tspan style="visibility:hidden">SECRET</tspan>ible']) {
      const special = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><text x="20" y="60">${content}</text></svg>`;
      writeFileSync(join(input.cwd, input.drawingPath), special); page = `<!doctype html><style>body{margin:0}</style>${special}`;
      const report = await compare(); assert.equal(report.passed, true, JSON.stringify(report.rows)); assert.deepEqual(report.rows.map(row => row.part), ['“Visible”']);
    }
    writeFileSync(join(input.cwd, input.drawingPath), svg);
  });
  await t.test('quoted local fragment paint resources stay safe while external resources fail', async t => {
    t.after(() => writeFileSync(join(input.cwd, input.drawingPath), svg));
    for (const resource of ['url(#paint)', "url('#paint')", 'url(&quot;#paint&quot;)']) {
      const special = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><defs><linearGradient id="paint"><stop stop-color="red"/></linearGradient><clipPath id="unused"><rect width="50" height="50"/></clipPath></defs><rect id="box" x="20" y="20" width="120" height="80" fill="${resource}"/></svg>`;
      writeFileSync(join(input.cwd, input.drawingPath), special); page = `<!doctype html><style>body{margin:0}</style>${special}`;
      assert.equal((await compare()).passed, true, resource);
      writeFileSync(join(input.cwd, input.drawingPath), special.replace('#paint', 'https://example.test/a.svg#paint'));
      await assert.rejects(compare(), /external|unsupported/i);
    }
    writeFileSync(join(input.cwd, input.drawingPath), svg);
  });
  await t.test('separate text nodes in one element are distinct visible occurrences', async () => {
    writeFileSync(join(input.cwd, input.drawingPath), '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><text x="20" y="60">2</text><text x="20" y="90">2</text></svg>');
    page = '<!doctype html><div style="position:absolute;left:20px;top:40px;line-height:30px">2<br>2</div>';
    const report = await compare(); assert.equal(report.passed, true, JSON.stringify(report.rows)); assert.equal(report.rows.length, 2);
    writeFileSync(join(input.cwd, input.drawingPath), svg);
  });
  await t.test('moved regions and duplicate ids fail visibly', async () => {
    page = `<!doctype html><style>body{margin:0}#score{transform:translate(0,20px)}</style>${svg}<script type="application/json" id="seed">{}</script>`;
    const report = await compare(); assert.equal(report.rows.find(row => row.part === '#score').status, 'region'); assert.match(report.rows.find(row => row.part === '#seed').actual, /duplicate/);
  });
  await t.test('nonzero SVG origin and decoded entity geometry compare against the rendered reference', async () => {
    const special = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="100 200 400 400"><g transform="translate(120 220)"><text id="label" x="0" y="20">Go &amp; win</text></g></svg>';
    writeFileSync(join(input.cwd, input.drawingPath), special); page = `<!doctype html><style>body{margin:0}svg{width:400px;height:400px}</style>${special}`;
    const report = await compare(); assert.equal(report.passed, true); assert.ok(report.rows.some(row => row.part === '“Go & win”'));
    writeFileSync(join(input.cwd, input.drawingPath), svg);
  });
  await t.test('malformed/empty/unsafe references and invalid viewport never produce empty pass', async () => {
    for (const source of ['<svg><text>bad</svg>', '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"/>', '<svg xmlns="http://www.w3.org/2000/svg"><text>no viewport</text></svg>', '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 -1 400"><text>bad</text></svg>', '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><image href="https://example.test/a.png"/></svg>', '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><rect id="same" width="10" height="10"/><rect id="same" x="20" width="10" height="10"/></svg>']) {
      writeFileSync(join(input.cwd, input.drawingPath), source); await assert.rejects(compare(), error => error.exitCode === 2);
    }
    copyFileSync(fixture, join(input.cwd, input.drawingPath));
  });
  await t.test('failed URL and HTTP error are execution errors', async () => {
    status = 404; await assert.rejects(compare(), error => error.exitCode === 5); status = 200;
    await assert.rejects(compareScreen({ ...input, url: 'http://127.0.0.1:1/', chromePath: chrome }, { env: profileEnv }), error => error.exitCode === 5);
  });
  await t.test('public CLI uses injected browser env, requires no Git and returns mismatch JSON', async () => {
    page = '<!doctype html><p>No required parts</p>';
    const stdout = sink(), stderr = sink();
    const code = await runPdd(['test', '--screen', input.url, '--drawing', input.drawingPath, '--json'], { cwd: input.cwd, env: { ...profileEnv, PDD_RUNTIME_URL: 'invalid', PDD_STATE_DIR: input.cwd }, stdout, stderr });
    assert.equal(code, 1, stderr.text); const report = JSON.parse(stdout.text); assert.equal(report.exit_code, 1); assert.equal(report.passed, false);
  });
});

test('public CLI requires effective text paint and literal displayed control labels', { skip: !chrome, timeout: 180000 }, async t => {
  const source = '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400"><text id="label" x="20" y="160">READY</text></svg>';
  const input = setup(t, source);
  let page = '';
  const server = createServer((_, res) => { res.writeHead(200, { 'content-type': 'text/html' }); res.end(page); });
  await new Promise(done => server.listen(0, '127.0.0.1', done));
  t.after(() => new Promise(done => { server.closeAllConnections(); server.close(done); }));
  const url = `http://127.0.0.1:${server.address().port}/`;
  const check = async (markup, style = '') => {
    page = `<style>body{margin:0}#label{position:absolute;left:20px;top:145px;font:16px serif;width:90px;height:22px;padding:0;border:0;${style}}</style>${markup}`;
    const stdout = sink(), stderr = sink();
    const code = await runPdd(['test', '--screen', url, '--drawing', input.drawingPath, '--json'], { cwd: input.cwd, env: { ...process.env, PDD_CHROME_PATH: chrome, PDD_RUNTIME_URL: 'invalid-offline', PDD_STATE_DIR: input.cwd }, stdout, stderr });
    return { code, stdout: stdout.text, stderr: stderr.text, report: stdout.text ? JSON.parse(stdout.text) : null };
  };
  for (const [name, markup] of [
    ['ordinary span', '<span id="label">READY</span>'],
    ...['text', 'search', 'tel', 'url', 'email', 'submit', 'button', 'reset'].map(type => [type, `<input id="label" type="${type}" value="READY">`]),
    ['textarea current value', '<textarea id="label">OLD</textarea><script>document.querySelector("textarea").value="READY"</script>'],
    ['select option label', '<select id="label"><option label="READY" selected>WRONG</option></select>'],
  ]) await t.test(`${name} keeps its literal visible label`, async () => {
    const result = await check(markup); assert.equal(result.code, 0, result.stderr || result.stdout); assert.equal(result.report.passed, true);
  });
  for (const markup of ['<span id="label">READY</span>', '<input id="label" value="READY">', '<textarea id="label">READY</textarea>', '<select id="label"><option>READY</option></select>']) await t.test(`transparent effective fill hides text in ${markup.split(/[ >]/)[0]}`, async () => {
    const result = await check(markup, '-webkit-text-fill-color:transparent');
    assert.equal(result.code, 1, result.stderr || result.stdout); assert.equal(result.report.rows.find(row => row.kind === 'text').status, 'hidden');
    if (markup.startsWith('<span')) assert.equal(result.report.rows.find(row => row.kind === 'id').status, 'hidden');
  });
  await t.test('effective fill can paint text despite transparent color', async () => {
    const result = await check('<span id="label">READY</span>', 'color:transparent;-webkit-text-fill-color:black'); assert.equal(result.code, 0, result.stderr || result.stdout);
  });
  for (const type of ['password', 'checkbox', 'radio', 'color', 'range', 'image', 'file', 'hidden']) await t.test(`${type} stored value is not a literal label`, async t => {
    t.after(() => writeFileSync(join(input.cwd, input.drawingPath), source));
    const value = type === 'color' ? '#123456' : type === 'range' ? '42' : 'READY';
    writeFileSync(join(input.cwd, input.drawingPath), source.replace('READY', value));
    const result = await check(`<input id="label" type="${type}" value="${value}">`);
    assert.equal(result.code, 1, result.stderr || result.stdout); assert.equal(result.report.rows.find(row => row.kind === 'text').status, 'missing');
    if (['password', 'checkbox', 'radio'].includes(type)) assert.equal(result.report.rows.find(row => row.kind === 'id').status, 'pass');
  });
  await t.test('ordinary numeric input keeps its literal value', async t => {
    t.after(() => writeFileSync(join(input.cwd, input.drawingPath), source));
    writeFileSync(join(input.cwd, input.drawingPath), source.replace('READY', '42'));
    const result = await check('<input id="label" type="number" value="42">', 'width:44px');
    assert.equal(result.code, 0, result.stderr || result.stdout);
    assert.equal(result.report.rows.find(row => row.kind === 'text').status, 'pass');
  });
  for (const [type, value] of [['date', '2026-10-28'], ['month', '2026-10'], ['week', '2026-W44'], ['time', '12:34'], ['datetime-local', '2026-10-28T12:34']]) await t.test(`${type} native formatting remains explicitly unproved`, async t => {
    t.after(() => writeFileSync(join(input.cwd, input.drawingPath), source));
    writeFileSync(join(input.cwd, input.drawingPath), source.replace('READY', value));
    const result = await check(`<input id="label" type="${type}" value="${value}">`);
    assert.equal(result.code, 5, result.stderr || result.stdout); assert.match(result.stderr, /unsupported.*format|format.*unsupported/i);
    writeFileSync(join(input.cwd, input.drawingPath), source);
  });
  for (const style of ['-webkit-text-security:disc', '-webkit-text-fill-color:transparent;-webkit-text-stroke:1px black', '-webkit-text-fill-color:transparent;text-shadow:0 0 1px black']) await t.test(`unsupported glyph rendering cannot manufacture a literal match: ${style}`, async () => {
    const result = await check('<span id="label">READY</span>', style); assert.equal(result.code, 5, result.stderr || result.stdout); assert.match(result.stderr, /unsupported.*text|text.*unsupported/i);
  });
  await t.test('private and stale control content never leaks into reports or supplies labels', async () => {
    const secret = 'PRIVATE_INPUT_VALUE_7301';
    const result = await check(`<input id="label" type="password" value="${secret}">`);
    assert.equal(result.code, 1); assert.ok(!`${result.stdout}${result.stderr}`.includes(secret));
    for (const markup of ['<textarea id="label">READY</textarea><script>document.querySelector("textarea").value="WRONG"</script>', '<select id="label"><option>READY</option><option selected>WRONG</option></select>', '<button id="label" value="READY">WRONG</button>']) {
      const wrong = await check(markup); assert.equal(wrong.code, 1, wrong.stderr || wrong.stdout); assert.equal(wrong.report.rows.find(row => row.kind === 'text').status, 'missing');
    }
  });
});

test('formatter keeps plain punctuation readable while neutralizing backslashes, pipes, newlines, HTML, and ANSI controls', () => {
  const literal = 'a|b c\\d e\\|f <img src=x onerror=alert(1)> &lt;tag&gt; \x1b[31m#score-box\x1b[0m';
  const output = formatScreenComparison({
    drawing: 'prompts/app.ui.svg',
    viewport: { width: 400, height: 400 },
    passed: false,
    rows: [
      { part: '#score-box', kind: 'id', expected: 'visible at (80, 133)', actual: 'absent', status: 'missing' },
      { part: literal, kind: 'text', expected: 'a\nb', actual: literal, status: 'missing' },
    ],
  });
  assert.ok(output.includes('prompts/app.ui.svg'), output);
  assert.ok(output.includes('| #score-box | id | visible at (80, 133) | absent | missing |'), output);
  assert.doesNotMatch(output, /\\#score\\-box/, output);
  assert.ok(output.includes(String.raw`a\|b`), output);
  assert.ok(output.includes(String.raw`c\\d`), output);
  assert.ok(output.includes(String.raw`e\\\|f`), output);
  assert.ok(output.includes('&lt;img src=x onerror=alert(1)&gt; &amp;lt;tag&amp;gt;'), output);
  assert.ok(!output.includes('<img'));
  assert.ok(!output.includes('\x1b'));
  assert.equal(output.split('\n').filter(line => line.startsWith('| ')).length, 4);
  assert.ok(output.includes('a b'));
  assert.match(output, /--look/);
});

test('public CLI refuses unestablished SVG geometry and keeps all rendered SVG ids required', { skip: !chrome, timeout: 180000 }, async t => {
  const wrap = body => `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400">${body}<text x="20" y="160">READY</text></svg>`;
  const input = setup(t);
  let page;
  const server = createServer((_, res) => { res.writeHead(200, { 'content-type': 'text/html' }); res.end(`<style>body{margin:0}</style>${page}`); });
  await new Promise(done => server.listen(0, '127.0.0.1', done));
  t.after(() => new Promise(done => { server.closeAllConnections(); server.close(done); }));
  const check = async (reference, actual = '') => {
    writeFileSync(join(input.cwd, input.drawingPath), wrap(reference)); page = actual.startsWith('<div') ? actual + wrap('') : wrap(actual);
    const stdout = sink(), stderr = sink();
    const code = await runPdd(['test', '--screen', `http://127.0.0.1:${server.address().port}/`, '--drawing', input.drawingPath, '--json'], { cwd: input.cwd, env: { ...process.env, PDD_CHROME_PATH: chrome, PDD_RUNTIME_URL: 'invalid-offline', PDD_STATE_DIR: input.cwd }, stdout, stderr });
    return { code, stderr: stderr.text, stdout: stdout.text, report: stdout.text ? JSON.parse(stdout.text) : null };
  };
  for (const [name, geometry] of [
    ['horizontal path', '<path id="rule" d="M20 40H180"'],
    ['vertical polyline', '<polyline id="rule" points="40,20 40,180"'],
  ]) await t.test(`${name} with visible stroke cannot vanish from the reference`, async () => {
    const result = await check(`${geometry} fill="none" stroke="black" stroke-width="6"/>`);
    assert.equal(result.code, 2, result.stderr || result.stdout); assert.match(result.stderr, /unsupported.*geometry|geometry.*unsupported/i);
  });
  for (const [name, geometry] of [
    ['horizontal line', '<line id="rule" x1="20" y1="40" x2="180" y2="40" stroke="black" stroke-width="6"/>'],
    ['vertical line', '<line id="rule" x1="40" y1="20" x2="40" y2="180" stroke="black" stroke-width="6"/>'],
    ['group containing an unlabelled line', '<g id="rule"><line x1="20" y1="40" x2="180" y2="40" stroke="black" stroke-width="6"/></g>'],
  ]) await t.test(`${name} with visible stroke uses stroke-expanded bounds (#3823)`, async () => {
    const missing = await check(geometry);
    assert.equal(missing.code, 1, missing.stderr || missing.stdout);
    assert.equal(missing.report.rows.find(row => row.part === '#rule')?.status, 'missing');
    const matched = await check(geometry, geometry);
    assert.equal(matched.code, 0, matched.stderr || matched.stdout);
    assert.equal(matched.report.rows.find(row => row.part === '#rule')?.status, 'pass');
  });
  for (const attrs of ['display="none"', 'visibility="hidden"', 'opacity="0"', 'stroke-opacity="0"', 'stroke="transparent"']) await t.test(`excluded degenerate paint remains excluded: ${attrs}`, async () => {
    const result = await check(`<line id="rule" x1="20" y1="40" x2="180" y2="40" stroke-width="6" ${attrs.includes('stroke=') ? '' : 'stroke="black"'} ${attrs}/>`);
    assert.equal(result.code, 0, result.stderr || result.stdout); assert.deepEqual(result.report.rows.map(row => row.part), ['“READY”']);
  });
  await t.test('inherited opacity and transparent local gradient strokes remain excluded', async () => {
    for (const reference of ['<g opacity="0"><line id="rule" x1="20" y1="40" x2="180" y2="40" stroke="black" stroke-width="6"/></g>', '<defs><linearGradient id="paint"><stop stop-color="transparent"/></linearGradient><filter id="unused"/></defs><line id="rule" x1="20" y1="40" x2="180" y2="40" stroke="url(#paint)" stroke-width="6" filter="url(#unused)"/>']) {
      const result = await check(reference); assert.equal(result.code, 0, result.stderr || result.stdout); assert.deepEqual(result.report.rows.map(row => row.part), ['“READY”']);
    }
  });
  await t.test('local use is already an explicit unsupported reference', async () => {
    const result = await check('<defs><rect id="shape" width="40" height="40"/></defs><use id="icon" href="#shape" x="20" y="20"/>');
    assert.equal(result.code, 2); assert.match(result.stderr, /unsupported.*use/i);
  });
  await t.test('textPath id cannot be supplied by the same words without that id', async () => {
    const reference = '<defs><path id="curve" d="M20 40H180"/></defs><text><textPath id="curved-label" href="#curve">Curved</textPath></text>';
    const missing = await check(reference, '<text x="20" y="40">Curved</text>');
    assert.equal(missing.code, 1, missing.stderr || missing.stdout); assert.equal(missing.report.rows.find(row => row.part === '#curved-label').status, 'missing');
    const positive = await check(reference, reference); assert.equal(positive.code, 0, positive.stderr || positive.stdout);
  });
  await t.test('a page use cannot silently serve as established painted geometry', async () => {
    const result = await check('<rect id="icon" x="20" y="20" width="40" height="40"/>', '<defs><rect id="shape" width="40" height="40"/></defs><use id="icon" href="#shape" x="20" y="20"/>');
    assert.equal(result.code, 5, result.stderr || result.stdout); assert.match(result.stderr, /unsupported.*use/i);
  });
  await t.test('page degenerate non-line stroke cannot supply an established id match', async () => {
    const result = await check('<rect id="rule" x="20" y="20" width="160" height="40"/>', '<path id="rule" d="M20 40H180" fill="none" stroke="black" stroke-width="6"/>');
    assert.equal(result.code, 5, result.stderr || result.stdout); assert.match(result.stderr, /unsupported.*geometry|geometry.*unsupported/i);
  });
  await t.test('ordinary SVG groups, HTML regions, local gradients and unused resources stay supported', async () => {
    const reference = '<defs><linearGradient id="paint"><stop stop-color="red"/></linearGradient><filter id="unused"/></defs><g id="icon"><rect x="20" y="20" width="40" height="40" fill="url(#paint)"/></g>';
    for (const actual of [reference, '<div id="icon" style="position:absolute;left:20px;top:20px;width:40px;height:40px;background:black"></div>']) {
      const result = await check(reference, actual); assert.equal(result.code, 0, result.stderr || result.stdout);
    }
  });
  await t.test('valid comments and literal CDATA never become executable reference content', async () => {
    const result = await check('<!-- <script>throw Error("must not execute")</script> --><text x="20" y="40"><![CDATA[<script>]]></text>', '<text x="20" y="40">&lt;script&gt;</text>');
    assert.equal(result.code, 0, result.stderr || result.stdout);
    assert.deepEqual(result.report.rows.map(row => [row.part, row.status]), [['“<script>”', 'pass'], ['“READY”', 'pass']]);
  });
  for (const comment of ['<!--outer<!-- nested -->', '<!-- unterminated', '<!-- bad -- content -->', '<!-- trailing --->']) await t.test(`malformed reference comments cannot pass: ${comment}`, async () => {
    const result = await check(comment); assert.equal(result.code, 2, result.stderr || result.stdout); assert.match(result.stderr, /comment|malformed/i);
  });
});

test('public CLI requires literal CDATA labels, distinct occurrences and visible geometry', { skip: !chrome, timeout: 180000 }, async t => {
  const wrap = body => `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400">${body}<text x="20" y="320">READY</text></svg>`;
  const input = setup(t);
  let page;
  // XML preserves CDATA_SECTION_NODE on the actual page as well as the reference.
  const server = createServer((_, res) => { res.writeHead(200, { 'content-type': 'image/svg+xml' }); res.end(page); });
  await new Promise(done => server.listen(0, '127.0.0.1', done));
  t.after(() => new Promise(done => { server.closeAllConnections(); server.close(done); }));
  const check = async (reference, actual = reference) => {
    writeFileSync(join(input.cwd, input.drawingPath), wrap(reference)); page = wrap(actual);
    const stdout = sink(), stderr = sink();
    const code = await runPdd(['test', '--screen', `http://127.0.0.1:${server.address().port}/`, '--drawing', input.drawingPath, '--json'], { cwd: input.cwd, env: { ...process.env, PDD_CHROME_PATH: chrome, PDD_RUNTIME_URL: 'invalid-offline', PDD_STATE_DIR: input.cwd }, stdout, stderr });
    return { code, stderr: stderr.text, stdout: stdout.text, report: stdout.text ? JSON.parse(stdout.text) : null };
  };
  const label = '<text id="label" x="20" y="40"><![CDATA[CDATA REQUIRED]]></text>';
  await t.test('CDATA on both sides is required literal text', async () => {
    const result = await check(label); assert.equal(result.code, 0, result.stderr || result.stdout);
    assert.deepEqual(result.report.rows.map(row => [row.part, row.status]), [['#label', 'pass'], ['“CDATA REQUIRED”', 'pass'], ['“READY”', 'pass']]);
  });
  await t.test('an id with wrong content cannot hide a CDATA label mismatch', async () => {
    const result = await check(label, '<text id="label" x="20" y="40">WRONG</text>');
    assert.equal(result.code, 1, result.stderr || result.stdout);
    assert.equal(result.report.rows.find(row => row.part === '“CDATA REQUIRED”')?.status, 'missing');
  });
  await t.test('mixed text and CDATA aggregate literally without parsing markup or entities', async () => {
    const result = await check('<text x="20" y="40">Alpha <![CDATA[<literal>&word]]> Omega</text>', '<text x="20" y="40">Alpha &lt;literal&gt;&amp;word Omega</text>');
    assert.equal(result.code, 0, result.stderr || result.stdout);
    assert.deepEqual(result.report.rows.map(row => [row.part, row.status]), [['“Alpha <literal>&word Omega”', 'pass'], ['“READY”', 'pass']]);
  });
  const repeated = '<text x="20" y="40"><![CDATA[SAME]]></text><text x="20" y="80">SA<![CDATA[ME]]></text>';
  await t.test('repeated mixed labels use distinct displayed occurrences', async () => {
    const result = await check(repeated); assert.equal(result.code, 0, result.stderr || result.stdout);
    assert.deepEqual(result.report.rows.map(row => [row.part, row.status]), [['“SAME”', 'pass'], ['“SAME”', 'pass'], ['“READY”', 'pass']]);
  });
  await t.test('one mixed occurrence cannot supply two required labels through ancestor aggregation', async () => {
    const result = await check(repeated, '<g><text x="20" y="40">SA<![CDATA[ME]]></text></g>');
    assert.equal(result.code, 1, result.stderr || result.stdout);
    assert.deepEqual(result.report.rows.filter(row => row.part === '“SAME”').map(row => row.status), ['pass', 'missing']);
  });
  await t.test('hidden and context-only reference CDATA stays excluded', async () => {
    const result = await check('<text display="none" x="20" y="40"><![CDATA[HIDDEN]]></text><g opacity="0"><text x="20" y="80"><![CDATA[TRANSPARENT]]></text></g><text data-context-only="true" x="20" y="120"><![CDATA[CONTEXT]]></text>', '');
    assert.equal(result.code, 0, result.stderr || result.stdout);
    assert.deepEqual(result.report.rows.map(row => row.part), ['“READY”']);
  });
  await t.test('hidden page CDATA cannot satisfy a visible required label', async () => {
    const result = await check(label, '<text id="label" visibility="hidden" x="20" y="40"><![CDATA[CDATA REQUIRED]]></text>');
    assert.equal(result.code, 1, result.stderr || result.stdout);
    assert.equal(result.report.rows.find(row => row.part === '“CDATA REQUIRED”')?.status, 'hidden');
  });
  await t.test('CDATA uses its rendered region instead of passing moved text', async () => {
    const result = await check(label, label.replace('y="40"', 'y="200"'));
    assert.equal(result.code, 1, result.stderr || result.stdout);
    assert.equal(result.report.rows.find(row => row.part === '“CDATA REQUIRED”')?.status, 'region');
  });
});

test('public CLI --look passes styled HTML within tolerance and rejects dropped stylesheets and collapsed boxes', { skip: !chrome, timeout: 180000 }, async t => {
  const ledgerDrawing = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 420 260">
    <rect width="420" height="260" fill="#0f172a"/>
    <g id="balance-card">
      <rect x="16" y="24" width="388" height="68" rx="10" fill="#1e293b" stroke="#38bdf8"/>
      <text x="32" y="64" fill="#f8fafc">BALANCE</text>
    </g>
    <g id="entry-list">
      <rect x="16" y="104" width="388" height="74" rx="10" fill="#1e293b" stroke="#334155"/>
      <text x="32" y="146" fill="#f8fafc">Coffee</text>
    </g>
    <g id="add-expense">
      <rect x="16" y="194" width="168" height="42" rx="8" fill="#0284c7"/>
      <text x="42" y="220" fill="#ffffff">Add Expense</text>
    </g>
  </svg>`;
  const input = setup(t, ledgerDrawing);
  let page = '';
  const server = createServer((_, res) => { res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' }); res.end(page); });
  await new Promise(done => server.listen(0, '127.0.0.1', done));
  t.after(() => new Promise(done => { server.closeAllConnections(); server.close(done); }));
  const url = `http://127.0.0.1:${server.address().port}/`;
  const runScreen = async (extraArgs = []) => {
    const stdout = sink(), stderr = sink();
    const code = await runPdd(['test', '--screen', url, '--drawing', input.drawingPath, ...extraArgs], {
      cwd: input.cwd,
      env: { ...process.env, PDD_CHROME_PATH: chrome, PDD_RUNTIME_URL: 'invalid-offline', PDD_STATE_DIR: input.cwd },
      stdout,
      stderr,
      gh: () => assert.fail('screen comparison must not authenticate'),
      fetch: () => assert.fail('screen comparison must not call the runtime'),
    });
    return { code, stdout: stdout.text, stderr: stderr.text };
  };

  await t.test('styled dark screen passes --look within tolerance without pixel equality', async () => {
    page = `<!doctype html><style>
      body { margin: 0; font-family: sans-serif; }
      main.ledger-shell { box-sizing: border-box; min-height: 260px; padding: 26px 20px; background: #111827; color: #f8fafc; }
      .ledger-card { box-sizing: border-box; background: #1e293b; border: 1px solid #334155; border-radius: 10px; padding: 18px 16px; }
      #balance-card { height: 66px; border-color: #38bdf8; margin-bottom: 14px; }
      #entry-list { height: 72px; margin-bottom: 16px; }
      .btn-primary { display: inline-flex; align-items: center; justify-content: center; width: 164px; height: 40px; background: #0284c7; color: #ffffff; border: 0; border-radius: 8px; font-weight: 600; }
    </style><main class="ledger-shell">
      <section id="balance-card" class="ledger-card"><span>BALANCE</span></section>
      <section id="entry-list" class="ledger-card"><span>Coffee</span></section>
      <button id="add-expense" class="btn-primary" type="button">Add Expense</button>
    </main>`;
    const jsonRun = await runScreen(['--look', '--json']);
    assert.equal(jsonRun.code, 0, jsonRun.stderr || jsonRun.stdout);
    const report = JSON.parse(jsonRun.stdout);
    assert.equal(report.passed, true, JSON.stringify(report.rows));
    assert.equal(report.look, true);
    assert.equal(report.rows.find(row => row.part === 'canvas')?.status, 'pass');
    assert.equal(report.rows.find(row => row.part === '#balance-card look')?.status, 'pass');
    assert.equal(report.rows.find(row => row.part === '#entry-list look')?.status, 'pass');
    assert.equal(report.rows.find(row => row.part === '#add-expense look')?.status, 'pass');

    const textRun = await runScreen(['--look']);
    assert.equal(textRun.code, 0, textRun.stderr || textRun.stdout);
    assert.match(textRun.stdout, /Parts, text, regions, order and look within tolerance; pixel equivalence is not required\./);
  });

  await t.test('unstyled HTML reports button geometry and adds paint failures with --look', async () => {
    page = `<!doctype html><main class="ledger-shell">
      <section id="balance-card" class="ledger-card"><h2>BALANCE</h2><p>$240.00</p></section>
      <section id="entry-list" class="ledger-card"><h2>RECENT</h2><p>Coffee</p></section>
      <p><button id="add-expense" class="btn-primary" type="button">Add Expense</button></p>
    </main>`;
    const withoutLook = await runScreen(['--json']);
    assert.equal(withoutLook.code, 1, withoutLook.stderr || withoutLook.stdout);
    const geometryRows = JSON.parse(withoutLook.stdout).rows;
    assert.deepEqual(geometryRows.filter(row => row.status !== 'pass').map(row => [row.part, row.status]), [
      ['#add-expense', 'region'],
    ]);

    const withLook = await runScreen(['--look', '--json']);
    assert.equal(withLook.code, 1, withLook.stderr || withLook.stdout);
    const report = JSON.parse(withLook.stdout);
    assert.equal(report.passed, false);
    assert.equal(report.rows.find(row => row.part === 'canvas')?.status, 'look');
    assert.equal(report.rows.find(row => row.part === '#balance-card look')?.status, 'look');
    assert.match(report.rows.find(row => row.part === '#balance-card look')?.actual || '', /unpainted box/);
    assert.equal(report.rows.find(row => row.part === '#entry-list look')?.status, 'look');
    assert.match(report.rows.find(row => row.part === '#entry-list look')?.actual || '', /unpainted box/);
    assert.equal(report.rows.find(row => row.part === '#add-expense look')?.status, 'look');
  });

  await t.test('light-mode screen that drops its stylesheet still fails --look on unpainted cards and 0px gap', async subtest => {
    subtest.after(() => writeFileSync(join(input.cwd, input.drawingPath), ledgerDrawing));
    const lightDrawing = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 420 220">
      <rect width="420" height="220" fill="#ffffff"/>
      <g id="balance-card">
        <rect x="16" y="24" width="388" height="68" rx="10" fill="#f8fafc" stroke="#cbd5e1"/>
        <text x="32" y="64" fill="#0f172a">BALANCE</text>
      </g>
      <g id="entry-list">
        <rect x="16" y="104" width="388" height="68" rx="10" fill="#f8fafc" stroke="#cbd5e1"/>
        <text x="32" y="144" fill="#0f172a">Coffee</text>
      </g>
    </svg>`;
    writeFileSync(join(input.cwd, input.drawingPath), lightDrawing);
    page = `<!doctype html><main>
      <section id="balance-card" style="height:64px">BALANCE</section>
      <section id="entry-list" style="height:64px">Coffee</section>
    </main>`;
    const result = await runScreen(['--look', '--json']);
    assert.equal(result.code, 1, result.stderr || result.stdout);
    const report = JSON.parse(result.stdout);
    assert.equal(report.rows.find(row => row.part === 'canvas')?.status, 'pass');
    assert.equal(report.rows.find(row => row.part === '#balance-card look')?.status, 'look');
    assert.equal(report.rows.find(row => row.part === '#entry-list look')?.status, 'look');
    assert.match(report.rows.find(row => row.part === '#entry-list look')?.actual || '', /unpainted box; gap 0px/);
  });

  await t.test('collapsed 320x14 board against 320x320 reference fails geometry with or without --look', async subtest => {
    subtest.after(() => writeFileSync(join(input.cwd, input.drawingPath), ledgerDrawing));
    const boardDrawing = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 400 400">
      <rect width="400" height="400" fill="#0f172a"/>
      <g id="board">
        <rect x="40" y="40" width="320" height="320" fill="#1e293b" stroke="#38bdf8"/>
        <text x="170" y="205" fill="#f8fafc">2048</text>
      </g>
    </svg>`;
    writeFileSync(join(input.cwd, input.drawingPath), boardDrawing);
    page = `<!doctype html><style>body{margin:0;background:#0f172a}#board{position:absolute;left:40px;top:193px;width:320px;height:14px;background:#1e293b;border:1px solid #38bdf8;color:#f8fafc;font-size:11px;line-height:14px;text-align:center}</style><div id="board">2048</div>`;
    const withoutLook = await runScreen(['--json']);
    assert.equal(withoutLook.code, 1, withoutLook.stderr || withoutLook.stdout);
    assert.equal(JSON.parse(withoutLook.stdout).rows.find(row => row.part === '#board')?.status, 'region');

    const withLook = await runScreen(['--look', '--json']);
    assert.equal(withLook.code, 1, withLook.stderr || withLook.stdout);
    const report = JSON.parse(withLook.stdout);
    assert.equal(report.passed, false);
    assert.equal(report.rows.find(row => row.part === '#board look')?.status, 'look');
    assert.match(report.rows.find(row => row.part === '#board look')?.actual || '', /size /);
  });

  await t.test('decorative blurred sibling elements do not break screen compare with or without --look', async () => {
    page = `<!doctype html><style>
      body { margin: 0; background: #111827; font-family: sans-serif; }
      .ambient-glow { position: fixed; right: 0; top: 0; width: 160px; height: 160px; background: #38bdf8; opacity: 0.2; filter: blur(32px); pointer-events: none; }
      main.ledger-shell { box-sizing: border-box; min-height: 260px; padding: 26px 20px; color: #f8fafc; }
      .ledger-card { box-sizing: border-box; background: #1e293b; border: 1px solid #334155; border-radius: 10px; padding: 18px 16px; }
      #balance-card { height: 66px; border-color: #38bdf8; margin-bottom: 14px; }
      #entry-list { height: 72px; margin-bottom: 16px; }
      .btn-primary { display: inline-flex; align-items: center; justify-content: center; width: 164px; height: 40px; background: #0284c7; color: #ffffff; border: 0; border-radius: 8px; font-weight: 600; }
    </style><div class="ambient-glow"></div><main class="ledger-shell">
      <section id="balance-card" class="ledger-card"><span>BALANCE</span></section>
      <section id="entry-list" class="ledger-card"><span>Coffee</span></section>
      <button id="add-expense" class="btn-primary" type="button">Add Expense</button>
    </main>`;
    const withoutLook = await runScreen(['--json']);
    assert.equal(withoutLook.code, 0, withoutLook.stderr || withoutLook.stdout);
    assert.equal(JSON.parse(withoutLook.stdout).passed, true);

    const withLook = await runScreen(['--look', '--json']);
    assert.equal(withLook.code, 0, withLook.stderr || withLook.stdout);
    assert.equal(JSON.parse(withLook.stdout).passed, true);
  });
});

test('the browser starts with a mock keychain and basic password store, so a fresh profile never asks the OS keychain', async t => {
  const input = setup(t), argsFile = join(input.cwd, 'chrome-args.json'), fake = join(input.cwd, 'fake-chrome');
  writeFileSync(fake, `#!${process.execPath}\nrequire('node:fs').writeFileSync(${JSON.stringify(argsFile)}, JSON.stringify(process.argv.slice(2)));\n`);
  chmodSync(fake, 0o755);
  await assert.rejects(compareScreen({ ...input, chromePath: fake }, { env: {} }), error => error.exitCode === 5);
  const args = JSON.parse(readFileSync(argsFile, 'utf8'));
  assert.ok(args.includes('--use-mock-keychain'), args.join(' '));
  assert.ok(args.includes('--password-store=basic'), args.join(' '));
});
