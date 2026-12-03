import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  IMMUTABLE_PROTECTED_PATHS, PLAYBOOK_NAMES, WorkflowValidationError,
  ejectPlaybook, loadPlaybook, loadWorkflow, parseYamlFrontmatter, unwrapEnvArgv, validateWorkflowConfig,
} from '../../src/autopilot/workflow-loader.mjs';
import { FAIL_CLOSED_REDACTED, redactJsonLine, redactOutbound, registerEnvSecrets } from '../../src/autopilot/secret-redaction.mjs';

const makeGitRepo = t => {
  const dir = mkdtempSync(join(tmpdir(), 'pdd-wf-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  execFileSync('git', ['init', '-q', '-b', 'main'], { cwd: dir });
  execFileSync('git', ['config', 'user.email', 't@example.com'], { cwd: dir });
  execFileSync('git', ['config', 'user.name', 't'], { cwd: dir });
  writeFileSync(join(dir, 'README.md'), '# Demo\n', 'utf8');
  execFileSync('git', ['add', '-A'], { cwd: dir });
  execFileSync('git', ['commit', '-qm', 'init'], { cwd: dir });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: dir });
  return dir;
};

test('all 11 bundled playbooks load and WORKFLOW.md validates zero-config Next-Gen defaults', () => {
  assert.equal(PLAYBOOK_NAMES.length, 11);
  for (const name of PLAYBOOK_NAMES) {
    const pb = loadPlaybook(name, { gitExec: () => null });
    assert.equal(pb.source, 'bundled');
    assert.ok(pb.content.trim().length > 20, `${name} must be non-empty`);
  }
  const wf = loadWorkflow({ gitExec: () => null });
  assert.equal(wf.source, 'bundled');
  assert.equal(wf.config.mode, 'observe');
  assert.equal(wf.config.allow_same_family_in_observe, true);
  assert.equal(wf.config.require_cross_family_in_auto, true);
  assert.equal(wf.config.buffer_minutes, 0);
  assert.equal(wf.config.max_open_prs, null);
  assert.equal(wf.config.appears_twice_action, 'ask_human');
  assert.equal(wf.config.prompt_space_handoff, 'auto-continue');
  assert.equal(wf.config.pr_style, '2-pr');
  assert.equal(wf.config.max_repair_rounds, 3);
  assert.equal(wf.config.closed_history_days, 120);
  for (const p of IMMUTABLE_PROTECTED_PATHS) assert.ok(wf.config.protected_paths.includes(p));
});

test('parseYamlFrontmatter supports subset YAML + JSON frontmatter and fails closed on smuggling/tabs/delimiters', () => {
  const { frontmatter, body } = parseYamlFrontmatter('---\nmode: observe\ntrusted_users: [alice, bob]\n---\nHello\n');
  assert.equal(frontmatter.mode, 'observe');
  assert.deepEqual(frontmatter.trusted_users, ['alice', 'bob']);
  assert.equal(body.trim(), 'Hello');

  const jsonFm = parseYamlFrontmatter('---\n{"mode":"auto","buffer_minutes":15}\n---\nBody\n');
  assert.equal(jsonFm.frontmatter.mode, 'auto');
  assert.equal(jsonFm.frontmatter.buffer_minutes, 15);

  assert.throws(() => parseYamlFrontmatter('mode: observe\n'), WorkflowValidationError);
  assert.throws(() => parseYamlFrontmatter('---\n\tmode: observe\n---\n'), WorkflowValidationError);
  assert.throws(() => parseYamlFrontmatter('---\n__proto__: {}\n---\n'), WorkflowValidationError);
  assert.throws(() => parseYamlFrontmatter('---\nmode: observe\nmode: auto\n---\n'), WorkflowValidationError);
});

test('validateWorkflowConfig validates Step 0-7 keys and agy plan-flag safety', () => {
  const base = {
    providers: {
      default: 'claude',
      claude: { family: 'anthropic', cmd: ['claude', '-p'], read_only_cmd: ['claude', '-p', '--permission-mode', 'plan'], prompt_via: 'stdin' },
    },
  };
  const cfg = validateWorkflowConfig({
    ...base,
    buffer_minutes: 30,
    max_open_prs: 5,
    appears_twice_action: 'auto_pr',
    prompt_space_handoff: 'pause-for-approval',
    pr_style: '1-pr',
    max_batch_size: 4,
    closed_history_days: 180,
    deeper_context: { sibling_repos: ['../sibling'], read_only_docs: ['https://docs.example.com'] },
  });
  assert.equal(cfg.buffer_minutes, 30);
  assert.equal(cfg.max_open_prs, 5);
  assert.equal(cfg.appears_twice_action, 'auto_pr');
  assert.equal(cfg.prompt_space_handoff, 'pause-for-approval');
  assert.equal(cfg.pr_style, '1-pr');
  assert.equal(cfg.max_batch_size, 4);
  assert.deepEqual(cfg.deeper_context.sibling_repos, ['../sibling']);

  assert.throws(() => validateWorkflowConfig({ ...base, appears_twice_action: 'invalid' }), err => err.field === 'appears_twice_action');
  assert.throws(() => validateWorkflowConfig({ ...base, pr_style: '3-pr' }), err => err.field === 'pr_style');
  assert.throws(() => validateWorkflowConfig({
    providers: {
      default: 'agy',
      agy: { family: 'google', cmd: ['agy'], read_only_cmd: ['agy', '--mode', 'plan', '--disable-slash-commands'], prompt_via: 'stdin' },
    },
  }), err => err.code === 'forbidden_agy_flags');

  assert.equal(unwrapEnvArgv(['/usr/bin/env', 'FOO=1', 'claude', '-p']).exe, 'claude');
});

test('trusted origin/<base> loader rejects git symlinks and ignores dirty working tree edits', t => {
  const repo = makeGitRepo(t);
  // Dirty working tree WORKFLOW.md is IGNORED (reads origin/main only!)
  writeFileSync(join(repo, 'WORKFLOW.md'), '---\nmode: auto\n---\n', 'utf8');
  const loaded = loadWorkflow({ cwd: repo });
  assert.equal(loaded.source, 'bundled');
  assert.equal(loaded.config.mode, 'observe');

  // Committed symlink on origin/main MUST be rejected fail-closed
  mkdirSync(join(repo, '.pdd', 'autopilot'), { recursive: true });
  writeFileSync(join(repo, 'secret.txt'), 'nope', 'utf8');
  symlinkSync('../../secret.txt', join(repo, '.pdd', 'autopilot', 'REVIEW.md'));
  execFileSync('git', ['add', '.pdd/autopilot/REVIEW.md', 'secret.txt'], { cwd: repo });
  execFileSync('git', ['commit', '-qm', 'add symlink'], { cwd: repo });
  execFileSync('git', ['update-ref', 'refs/remotes/origin/main', 'HEAD'], { cwd: repo });
  assert.throws(() => loadPlaybook('REVIEW.md', { cwd: repo }), err => err.code === 'symlink_rejected');
});

test('ejectPlaybook copies safely, requires --force to overwrite, and rejects symlinks', t => {
  const repo = makeGitRepo(t);
  const first = ejectPlaybook('WORKFLOW.md', { cwd: repo });
  assert.equal(first.overwritten, false);
  assert.ok(existsSync(first.writtenPath));
  assert.throws(() => ejectPlaybook('WORKFLOW.md', { cwd: repo }), err => err.code === 'file_exists');
  const second = ejectPlaybook('WORKFLOW.md', { cwd: repo, force: true });
  assert.equal(second.overwritten, true);
  assert.match(readFileSync(second.writtenPath, 'utf8'), /mode: observe/);

  // Symlink target MUST be rejected even with --force
  const outside = join(repo, 'outside.txt');
  writeFileSync(outside, 'keep', 'utf8');
  mkdirSync(join(repo, '.pdd', 'autopilot'), { recursive: true });
  symlinkSync(outside, join(repo, '.pdd', 'autopilot', 'REVIEW.md'));
  assert.throws(() => ejectPlaybook('REVIEW.md', { cwd: repo, force: true }), err => err.code === 'symlink_rejected');
  assert.equal(readFileSync(outside, 'utf8'), 'keep');
});

test('secret-redaction scrubs tokens, webhooks, credentials, and fails closed', () => {
  registerEnvSecrets({ TEST_API_KEY: 'sk-super-secret-value-9999' });
  const text = redactOutbound('token=ghp_abcdefghijklmnopqrstuvwxyz0123456789 url=https://user:pass@example.com key=sk-super-secret-value-9999');
  assert.doesNotMatch(text, /ghp_|pass@|sk-super-secret/);
  const json = redactJsonLine({ api_key: 'secret123', webhook: 'https://hooks.slack.com/services/T1/B1/SECRET', ok: true });
  assert.doesNotMatch(json, /secret123|hooks\.slack\.com/);
  assert.equal(redactOutbound('hi', [], { redactor: () => { throw new Error('boom'); } }), FAIL_CLOSED_REDACTED);
});
