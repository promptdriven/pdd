import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, realpathSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { runTry } from '../src/runtime-seam.mjs';

// #3868: a prompt that links a `.ui.svg` with image syntax under `## Appearance` opens on the Screen tab.
const PROSE = '# Snake\n\nA one-player Snake game.\n\n## Controls\n\n- Start (button, id `start`).\n';
const story = '# Play Snake\n\nAs a player, I want to start the game, so that the snake moves.\n\n## Acceptance criteria\n\n1. Opening the screen shows status "Ready".\n';
const scenario = {
  entry_path: 'prompts/snake.prompt.md',
  steps: [{ id: 'open', op: 'render', input: { state: {} }, checks: { '1': [['result', '/state/status', '=', 'ready']] } }],
};

function repoWith(t, appearance, { withStory = true } = {}) {
  const base = realpathSync(mkdtempSync(join(tmpdir(), 'pdd-ui-svg-tab-')));
  t.after(() => rmSync(base, { recursive: true, force: true }));
  const root = join(base, 'repo');
  const files = {
    'prompts/snake.prompt.md': `${PROSE}\n## Appearance\n\n${appearance}\n`,
    'prompts/views/ready__board.ui.svg': '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 10 10"><rect width="10" height="10"/></svg>\n',
    ...(withStory ? { 'user_stories/snake.md': story, 'tests/snake.json': `${JSON.stringify(scenario, null, 2)}\n` } : {}),
  };
  for (const [rel, body] of Object.entries(files)) {
    mkdirSync(dirname(join(root, rel)), { recursive: true });
    writeFileSync(join(root, rel), body);
  }
  const git = (...args) => execFileSync('git', args, { cwd: root, encoding: 'utf8' });
  git('init', '-q');
  git('add', '.');
  git('-c', 'user.name=Test', '-c', 'user.email=test@example.invalid', 'commit', '-qm', 'init');
  return { root, state: join(base, 'state') };
}

async function forwardedOptions(repo, words, options = {}) {
  const seen = [];
  const sink = { write() {} };
  const code = await runTry({ cwd: repo.root, words, options }, {
    stdout: sink,
    stderr: sink,
    env: { ...process.env, PDD_STATE_DIR: repo.state },
    runTry: async input => { seen.push(input.options); return 0; },
  });
  assert.equal(code, 0);
  assert.equal(seen.length, 1);
  return seen[0];
}

const IMAGE = '![Snake board](views/ready__board.ui.svg)';

test('3868: Story and direct prompt with an Appearance .ui.svg image link open on the Screen tab', async t => {
  const repo = repoWith(t, IMAGE);
  assert.equal((await forwardedOptions(repo, ['snake']))['--tab'], 'screen');
  assert.equal((await forwardedOptions(repo, ['prompts/snake.prompt.md']))['--tab'], 'screen');
  assert.equal((await forwardedOptions(repoWith(t, IMAGE, { withStory: false }), ['prompts/snake.prompt.md']))['--tab'], 'screen');
});

test('3868: plain links, code, other sections and explicit --tab keep their tab', async t => {
  for (const appearance of [
    '[Snake board](views/ready__board.ui.svg)',
    `\`${IMAGE}\``,
    `\`\`\`markdown\n${IMAGE}\n\`\`\``,
    'Dark theme.\n\n## Notes\n\n' + IMAGE,
  ]) {
    const repo = repoWith(t, appearance);
    assert.equal((await forwardedOptions(repo, ['snake']))['--tab'], undefined, appearance);
    assert.equal((await forwardedOptions(repo, ['prompts/snake.prompt.md']))['--tab'], undefined, appearance);
  }
  assert.equal((await forwardedOptions(repoWith(t, IMAGE), ['snake'], { '--tab': 'call' }))['--tab'], 'call');
});
