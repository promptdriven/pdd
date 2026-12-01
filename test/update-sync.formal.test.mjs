import './helpers/test-home.mjs';
import test from 'node:test';
import assert from 'node:assert/strict';
import { promptHeaderHash } from '../src/file-owner.mjs';
import {
  analyzeChangedMap,
  evaluateChangedMap,
  formatChangedMapText,
  reminderForModule,
} from '../src/core/changed-map.mjs';

const PROMPT_PATH = 'prompts/spec.prompt.md';
const PROMPT_OLD = '# Spec\n\nOwn `src/a.mjs`, `src/b.mjs`, `config/c.json`.\n\n## Domain decisions\n- Old rule.\n';
const PROMPT_CUR = '# Spec\n\nOwn `src/a.mjs`, `src/b.mjs`, `config/c.json`.\n\n## Domain decisions\n- Current rule.\n';
const OLD_HASH = promptHeaderHash(PROMPT_OLD);
const CUR_HASH = promptHeaderHash(PROMPT_CUR);

const GROUP_PRECEDENCE = ['prompt-missing', 'prompt-stale', 'deleted', 'changed', 'prompt-changed', 'reconciled', 'current'];

function expectedModuleStatus({ deleted, promptMissing = false, headerKind, codeChanged, promptChanged }) {
  if (deleted) return 'deleted';
  if (promptMissing) return 'prompt-missing';
  if (headerKind === 'legacy-stale') return 'prompt-stale';
  if (codeChanged) return promptChanged ? 'reconciled' : 'changed';
  return promptChanged ? 'prompt-changed' : 'current';
}

function expectedGroupStatus(statuses) {
  for (const candidate of GROUP_PRECEDENCE) {
    if (statuses.includes(candidate)) return candidate;
  }
  return 'current';
}

function expectedReminder(path, owner, status) {
  if (status === 'changed') return `Verify ${owner} still matches ${path} (OK for pure bugfixes or split prompt/code PRs).`;
  if (status === 'prompt-changed') return `${owner} changed; regenerate or verify ${path} (OK when the edit does not change behavior).`;
  return null;
}

function makeModuleContent(headerKind, bodyLine) {
  if (headerKind === 'binding') return `{"v": ${bodyLine}}\n`;
  if (headerKind === 'hashless-prompt') return `// Prompt: ${PROMPT_PATH}\n\nexport const v = ${bodyLine};\n`;
  if (headerKind === 'hashless-generated') return `// Generated from ${PROMPT_PATH}\n\nexport const v = ${bodyLine};\n`;
  if (headerKind === 'legacy-stale') return `// Generated from ${PROMPT_PATH} (sha256: ${OLD_HASH}).\n\nexport const v = ${bodyLine};\n`;
  if (headerKind === 'legacy-current') return `// Generated from ${PROMPT_PATH} (sha256: ${CUR_HASH}).\n\nexport const v = ${bodyLine};\n`;
  throw new Error(`Unknown headerKind: ${headerKind}`);
}

function buildPorts({ modules, promptChanged, promptMissing = false, promptChangeKind = promptChanged ? 'modified' : 'none' }) {
  const fileMap = new Map(promptMissing ? [] : [[PROMPT_PATH, Buffer.from(PROMPT_CUR, 'utf8')]]);
  const bindingModules = [];
  const workingEntries = [];
  const diffChunks = [];

  if (promptChangeKind === 'modified') {
    workingEntries.push({ path: PROMPT_PATH, status: 'M', renamedFrom: null, deleted: false, untracked: false });
    diffChunks.push([
      `diff --git a/${PROMPT_PATH} b/${PROMPT_PATH}`,
      `--- a/${PROMPT_PATH}`,
      `+++ b/${PROMPT_PATH}`,
      '@@ -1 +1 @@',
      '-Old rule.',
      '+Current rule.',
    ].join('\n'));
  } else if (promptChangeKind === 'staged-added') {
    workingEntries.push({ path: PROMPT_PATH, status: 'A', renamedFrom: null, deleted: false, untracked: false });
  } else if (promptChangeKind === 'untracked') {
    workingEntries.push({ path: PROMPT_PATH, status: 'A', renamedFrom: null, deleted: false, untracked: true });
  }

  for (const mod of modules) {
    if (mod.headerKind === 'binding') {
      bindingModules.push({ module: mod.path, prompt: PROMPT_PATH });
    }
    const kind = mod.codeChangeKind ?? (mod.codeChanged ? 'diff' : 'none');
    if (!mod.deleted) {
      const content = kind === 'staged-empty' ? '' : makeModuleContent(mod.headerKind, kind === 'none' ? 1 : 2);
      fileMap.set(mod.path, Buffer.from(content, 'utf8'));
    }
    if (mod.deleted) {
      workingEntries.push({ path: mod.path, status: 'D', renamedFrom: null, deleted: true, untracked: false });
    } else if (kind === 'diff') {
      workingEntries.push({ path: mod.path, status: 'M', renamedFrom: null, deleted: false, untracked: false });
      diffChunks.push([
        `diff --git a/${mod.path} b/${mod.path}`,
        `--- a/${mod.path}`,
        `+++ b/${mod.path}`,
        '@@ -1 +1 @@',
        `-export const v = 1;`,
        `+export const v = 2;`,
      ].join('\n'));
    } else if (kind === 'renamed') {
      workingEntries.push({ path: mod.path, status: 'R', renamedFrom: `${mod.path}.old`, deleted: false, untracked: false });
    } else if (kind === 'staged-added') {
      workingEntries.push({ path: mod.path, status: 'A', renamedFrom: null, deleted: false, untracked: false });
    } else if (kind === 'staged-empty') {
      workingEntries.push({ path: mod.path, status: 'A', renamedFrom: null, deleted: false, untracked: false });
      diffChunks.push([
        `diff --git a/${mod.path} b/${mod.path}`,
        'new file mode 100644',
        'index 0000000..e69de29',
      ].join('\n'));
    } else if (kind === 'untracked') {
      workingEntries.push({ path: mod.path, status: 'A', renamedFrom: null, deleted: false, untracked: true });
    }
  }

  if (bindingModules.length) {
    fileMap.set('pdd-bindings.json', Buffer.from(JSON.stringify({ schema_version: 'pdd.bindings.v1', modules: bindingModules }), 'utf8'));
  }

  const allFiles = [...new Set([...fileMap.keys(), ...modules.map(m => m.path)])].sort();
  const readBytes = (rel, limit) => {
    const buf = fileMap.get(rel);
    if (!buf) return { status: 'missing', bytes: null };
    return buf.length > limit ? { status: 'too-large', bytes: null } : { status: 'ok', bytes: buf };
  };
  const probeBytes = (rel, limit) => {
    const buf = fileMap.get(rel);
    if (!buf) return { status: 'missing', bytes: null };
    return { status: 'ok', bytes: buf.subarray(0, limit) };
  };
  const allEntries = allFiles.map(path => {
    const dirty = workingEntries.find(e => e.path === path);
    return dirty
      ? { ...dirty, trackedOnly: false }
      : { path, status: 'M', renamedFrom: null, deleted: false, untracked: false, trackedOnly: true };
  });

  return {
    gitRoot: () => '/virtual-repo',
    realCwd: () => '/virtual-repo',
    files: () => allFiles,
    readBytes,
    probeBytes,
    gitWorkingEntries: () => workingEntries,
    gitAllEntries: () => allEntries,
    gitUnifiedDiff: (_root, _range, paths) => diffChunks.filter(c => paths.some(p => c.includes(`b/${p}`))).join('\n'),
  };
}

test('formal grid: single-module classification, reminder parity, and --check exit invariants across all 84 state cells', t => {
  const headerKinds = ['hashless-prompt', 'hashless-generated', 'binding', 'legacy-stale', 'legacy-current'];
  const codeChangeKinds = ['none', 'diff', 'renamed', 'untracked'];
  let cells = 0;

  for (const deleted of [false, true]) {
    for (const headerKind of headerKinds) {
      // Only bound modules stay owned after deletion on disk.
      if (deleted && headerKind !== 'binding') continue;
      for (const codeChangeKind of codeChangeKinds) {
        if (deleted && codeChangeKind !== 'none') continue;
        const codeChanged = codeChangeKind !== 'none';
        for (const promptChanged of [false, true]) {
          for (const check of [false, true]) {
            const modPath = headerKind === 'binding' ? 'config/c.json' : 'src/a.mjs';
            const ports = buildPorts({
              modules: [{ path: modPath, deleted, headerKind, codeChangeKind }],
              promptChanged,
            });
            const res = evaluateChangedMap({ cwd: '/virtual-repo', all: true, check }, ports);
            assert.equal(res.error, null, `unexpected error: ${res.error}`);

            const expectedStatus = expectedModuleStatus({ deleted, headerKind, codeChanged, promptChanged });
            const mod = res.report.modules.find(m => m.path === modPath);
            assert.ok(mod, `module ${modPath} present`);
            assert.equal(mod.status, expectedStatus);
            assert.equal(res.report.prompts[0].status, expectedStatus);
            assert.equal(res.report.prompts[0].prompt_changed, promptChanged);

            const expectedMsg = expectedReminder(modPath, PROMPT_PATH, expectedStatus);
            assert.equal(reminderForModule(mod), expectedMsg);

            const isFailing = expectedStatus === 'deleted' || expectedStatus === 'prompt-missing' || expectedStatus === 'prompt-stale';
            assert.equal(res.report.drifted.length, isFailing ? 1 : 0);
            assert.equal(res.report.reminders.length, expectedMsg ? 1 : 0);
            if (expectedMsg) {
              assert.deepEqual(res.report.reminders[0], {
                path: modPath,
                owner: PROMPT_PATH,
                status: expectedStatus,
                message: expectedMsg,
              });
              assert.ok(res.report.prompts[0].instructions.includes(expectedMsg));
            }
            // Drifted and reminders must stay strictly disjoint.
            assert.equal(res.report.drifted.length > 0 && res.report.reminders.length > 0, false);

            const expectedExit = check && isFailing ? 1 : 0;
            assert.equal(res.exitCode, expectedExit);
            assert.equal(res.report.ok, expectedExit === 0);

            const text = formatChangedMapText(res.report, `pdd status --changed (${res.report.mode})`);
            assert.ok(text.includes(`${modPath} [${expectedStatus}]`), text);
            assert.equal(text.includes(`reminder: ${expectedMsg}`), Boolean(expectedMsg));
            cells++;
          }
        }
      }
    }
  }

  // Also verify prompt-missing cells for active modules (header + binding, check false/true) without aborting.
  for (const headerKind of ['hashless-prompt', 'binding']) {
    for (const check of [false, true]) {
      const modPath = headerKind === 'binding' ? 'config/c.json' : 'src/a.mjs';
      const ports = buildPorts({
        modules: [{ path: modPath, deleted: false, headerKind, codeChangeKind: 'none' }],
        promptChanged: false,
        promptMissing: true,
      });
      const res = evaluateChangedMap({ cwd: '/virtual-repo', all: true, check }, ports);
      assert.equal(res.error, null, `prompt-missing must not throw/abort: ${res.error}`);
      assert.equal(res.report.modules[0].status, 'prompt-missing');
      assert.equal(res.report.modules[0].certain, false);
      assert.equal(res.report.prompts[0].status, 'prompt-missing');
      assert.deepEqual(res.report.drifted, [{ path: modPath, owner: PROMPT_PATH, status: 'prompt-missing' }]);
      assert.equal(res.exitCode, check ? 1 : 0);
      assert.equal(res.report.ok, !check);
      cells++;
    }
  }

  assert.equal(cells, 88);
  t.diagnostic(`bounds: ${cells} single-module state cells verified against real changed-map`);
});

test('formal grid: two-module prompt group aggregation precedence and non-masking reminders', t => {
  const variantsA = [
    { deleted: false, headerKind: 'hashless-prompt', codeChanged: false },
    { deleted: false, headerKind: 'hashless-prompt', codeChanged: true },
    { deleted: false, headerKind: 'legacy-stale', codeChanged: false },
    { deleted: false, headerKind: 'legacy-stale', codeChanged: true },
  ];
  const variantsB = [
    { deleted: false, headerKind: 'binding', codeChanged: false },
    { deleted: false, headerKind: 'binding', codeChanged: true },
    { deleted: true, headerKind: 'binding', codeChanged: false },
  ];

  let pairs = 0;
  for (const promptChanged of [false, true]) {
    for (const a of variantsA) {
      for (const b of variantsB) {
        const ports = buildPorts({
          modules: [
            { path: 'src/a.mjs', ...a },
            { path: 'config/c.json', ...b },
          ],
          promptChanged,
        });
        const cm = analyzeChangedMap({ cwd: '/virtual-repo', all: true }, ports);
        assert.equal(cm.ok, true, cm.error);
        const upd = evaluateChangedMap({ cwd: '/virtual-repo', all: true, check: true }, ports);
        assert.equal(upd.error, null, upd.error);

        const statusA = expectedModuleStatus({ ...a, promptChanged });
        const statusB = expectedModuleStatus({ ...b, promptChanged });
        const expectedGroup = expectedGroupStatus([statusA, statusB]);

        assert.equal(cm.report.prompts[0].status, expectedGroup);
        assert.equal(upd.report.prompts[0].status, expectedGroup);
        assert.equal(upd.report.prompts[0].prompt_changed, promptChanged);

        const expectedReminders = [
          { path: 'config/c.json', status: statusB },
          { path: 'src/a.mjs', status: statusA },
        ].flatMap(({ path, status }) => {
          const message = expectedReminder(path, PROMPT_PATH, status);
          return message ? [{ path, owner: PROMPT_PATH, status, message }] : [];
        });
        assert.deepEqual(upd.report.reminders, expectedReminders);
        for (const rem of expectedReminders) {
          assert.ok(upd.report.prompts[0].instructions.includes(rem.message));
        }

        const expectedDrifted = [
          { path: 'config/c.json', status: statusB },
          { path: 'src/a.mjs', status: statusA },
        ].filter(m => m.status === 'deleted' || m.status === 'prompt-stale')
          .map(m => ({ path: m.path, owner: PROMPT_PATH, status: m.status }));
        assert.deepEqual(upd.report.drifted, expectedDrifted);
        assert.equal(upd.exitCode, expectedDrifted.length > 0 ? 1 : 0);
        pairs++;
      }
    }
  }

  assert.equal(pairs, 24);
  t.diagnostic(`bounds: ${pairs} two-module prompt-group combinations verified`);
});

test('formal grid: files scope parity with working-tree and all scopes across staged, empty, renamed, and untracked transitions', t => {
  const promptKinds = ['none', 'modified', 'staged-added', 'untracked'];
  const codeKinds = ['none', 'diff', 'renamed', 'staged-added', 'staged-empty', 'untracked'];
  let cells = 0;

  for (const promptChangeKind of promptKinds) {
    const promptChanged = promptChangeKind !== 'none';
    for (const codeChangeKind of codeKinds) {
      const codeChanged = codeChangeKind !== 'none';
      const headerKind = codeChangeKind === 'staged-empty' ? 'binding' : 'hashless-prompt';
      const modPath = headerKind === 'binding' ? 'config/c.json' : 'src/a.mjs';
      const ports = buildPorts({
        modules: [{ path: modPath, deleted: false, headerKind, codeChangeKind }],
        promptChangeKind,
      });

      const expectedStatus = expectedModuleStatus({ deleted: false, headerKind, codeChanged, promptChanged });
      const expectedMsg = expectedReminder(modPath, PROMPT_PATH, expectedStatus);
      const scopes = [
        { name: 'all', opts: { cwd: '/virtual-repo', all: true } },
        { name: 'files:prompt', opts: { cwd: '/virtual-repo', files: [PROMPT_PATH] } },
        { name: 'files:module', opts: { cwd: '/virtual-repo', files: [modPath] } },
        ...(promptChanged || codeChanged ? [{ name: 'working-tree', opts: { cwd: '/virtual-repo' } }] : []),
      ];

      for (const scope of scopes) {
        const upd = evaluateChangedMap(scope.opts, ports);
        assert.equal(upd.error, null, `${scope.name} (${promptChangeKind}/${codeChangeKind}): ${upd.error}`);
        const mod = upd.report.modules.find(m => m.path === modPath);
        assert.ok(mod, `${scope.name} missing ${modPath}`);
        assert.equal(mod.status, expectedStatus, `${scope.name} (${promptChangeKind}/${codeChangeKind})`);
        assert.equal(upd.report.prompts[0].prompt_changed, promptChanged, `${scope.name} (${promptChangeKind}/${codeChangeKind})`);
        assert.equal(upd.report.reminders.length, expectedMsg ? 1 : 0, `${scope.name} (${promptChangeKind}/${codeChangeKind})`);
        if (codeChangeKind === 'renamed') {
          assert.equal(mod.renamed_from, `${modPath}.old`, `${scope.name} renamed_from`);
        }
        if (codeChangeKind === 'staged-added' || codeChangeKind === 'untracked') {
          assert.equal(mod.diff_stats.added, 3, `${scope.name} whole-file added count`);
        }
      }
      cells++;
    }
  }

  assert.equal(cells, 24);
  t.diagnostic(`bounds: ${cells} scope-parity cells verified across working-tree, all, files:prompt, and files:module`);
});
