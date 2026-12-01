// Prompt: prompts/cli/status.prompt.md
import { lstatSync, realpathSync, statSync } from 'node:fs';
import { isAbsolute, join, posix, relative, resolve, sep } from 'node:path';
import { findOwners } from '../file-owner.mjs';
import { runtimePreflightSlice } from '../runtime-seam.mjs';
import { gitFiles, resolveRepoRoot } from '../shared/git-context.mjs';
import { readBoundedUtf8 } from '../shared/safe-read.mjs';
import { evaluateChangedMap, formatChangedMapText } from './changed-map.mjs';
import { loadVerifyConfig, matchVerifyPaths } from './verify-paths.mjs';

const START = '<!-- pdd:start -->';
const END = '<!-- pdd:end -->';
const FILES_GROUP_THRESHOLD = 20;
const NON_GIT_MESSAGE = 'pdd status needs a Git repository.\nFix: run it inside your project, or run `git init`.';

const canonicalPath = value => typeof value === 'string' && value.trim().length > 0 && value.length <= 1000 && !isAbsolute(value)
  && !/[\\\x00-\x1f\x7f]/.test(value) && !value.split('/').some(part => !part || part === '.' || part === '..' || part.toLowerCase() === '.git');

function hasBalancedPddBlock(text) {
  const lines = String(text ?? '').split(/\r?\n/);
  const starts = [], ends = [];
  for (let i = 0; i < lines.length; i++) {
    if (lines[i] === START) starts.push(i);
    if (lines[i] === END) ends.push(i);
  }
  return starts.length === 1 && ends.length === 1 && starts[0] < ends[0];
}

function readInstructionBlockState(root) {
  const realRoot = (() => { try { return realpathSync(root); } catch { return resolve(root); } })();
  let fallback = null;
  for (const name of ['CLAUDE.md', 'AGENTS.md']) {
    const full = join(root, name);
    let st;
    try { st = lstatSync(full); } catch { continue; }
    let target = full;
    if (st.isSymbolicLink()) {
      try {
        const resolved = realpathSync(full);
        const rel = relative(realRoot, resolved);
        if (!rel || rel.startsWith('..') || isAbsolute(rel) || !statSync(resolved).isFile()) {
          if (!fallback) fallback = { instruction_file: name, has_pdd_block: false };
          continue;
        }
        target = resolved;
      } catch {
        if (!fallback) fallback = { instruction_file: name, has_pdd_block: false };
        continue;
      }
    }
    try {
      const content = readBoundedUtf8(target, { maxBytes: 256 * 1024, noFollow: true });
      if (hasBalancedPddBlock(content)) return { instruction_file: name, has_pdd_block: true };
      if (!fallback) fallback = { instruction_file: name, has_pdd_block: false };
    } catch {
      if (!fallback) fallback = { instruction_file: name, has_pdd_block: false };
    }
  }
  return fallback ?? { instruction_file: null, has_pdd_block: false };
}

function stopError(exitCode, message) {
  const err = new Error(message);
  err.exitCode = exitCode;
  return err;
}

export async function inspectStatus(
  { cwd = process.cwd(), paths = [], files = false, changed = false, from, branch = false, all = false, check = false } = {},
  ports = {},
) {
  const changedMode = Boolean(changed || from !== undefined || branch || check);
  if (files && changedMode) {
    throw stopError(2, 'Cannot combine --files with --changed, --from, --branch, or --check.');
  }
  if (files && paths.length > 0) {
    throw stopError(2, 'pdd status --files does not accept explicit file paths.');
  }
  if (all && !files && !changedMode) {
    throw stopError(2, 'Use --all with --files or with --changed / --check.');
  }

  const root = await (ports.resolveRepoRoot ?? resolveRepoRoot)(cwd, ports);
  if (!root) {
    throw stopError(2, NON_GIT_MESSAGE);
  }

  let changedFiles = [];
  let changedMapReport = null;
  let changedExitCode = 0;
  let targetPaths = [];

  if (changedMode) {
    const evalResult = evaluateChangedMap({ cwd, files: paths, from, all, branch, check }, ports);
    if (evalResult.error !== null) {
      const msg = evalResult.error === 'This command works inside a Git repository.' ? NON_GIT_MESSAGE : evalResult.error;
      throw stopError(evalResult.exitCode, msg);
    }
    changedMapReport = evalResult.report;
    changedExitCode = evalResult.exitCode;
    changedFiles = [...(changedMapReport.scope?.files ?? [])];
    targetPaths = changedFiles;
  } else if (paths.length > 0) {
    const base = realpathSync(cwd);
    const explicitPaths = [];
    for (const typed of paths) {
      const rel = relative(root, resolve(base, typed)).split(sep).join('/');
      if (!canonicalPath(rel)) {
        throw stopError(2, `${typed} is not a file path inside this repository.`);
      }
      explicitPaths.push(rel);
    }
    targetPaths = [...new Set(explicitPaths)].sort();
  }

  const { findTests } = ports.preflightSlice ?? runtimePreflightSlice();
  const discovered = findTests({ root, excludeFixtureProjects: true });
  const promptPaths = [...discovered.discoveryVisible].filter(path => path.endsWith('.prompt.md')).sort();
  const storyPaths = discovered.stories.map(s => s.path).sort();
  const testPaths = discovered.tests.map(t => t.path).sort();
  const orphanPaths = discovered.orphans.map(o => o.path).sort();

  let ownership = [];
  if (changedMode && changedMapReport?.scope?.kind === 'all') {
    const seen = new Set();
    for (const mod of changedMapReport.modules) {
      if (seen.has(mod.path)) continue;
      seen.add(mod.path);
      ownership.push({
        path: mod.path,
        owner: mod.owners?.[0] ?? mod.owner ?? null,
        owners: mod.owners ?? (mod.owner ? [mod.owner] : []),
        source: mod.source ?? null,
        certain: mod.certain ?? true,
        note: mod.note ?? '',
      });
    }
  } else if (targetPaths.length) {
    ownership = findOwners(
      { root, paths: targetPaths },
      { ...(ports.files ? { files: ports.files } : { files: () => gitFiles(root) }), ...(ports.read ? { read: ports.read } : {}) },
    ).files;
  }

  const { instruction_file, has_pdd_block } = readInstructionBlockState(root);
  const verifyConfig = loadVerifyConfig(root);
  const matchedVerify = matchVerifyPaths(verifyConfig, targetPaths).matched;

  return {
    schema_version: 'pdd.status.v1',
    root,
    instruction_file,
    has_pdd_block,
    counts: {
      prompts: promptPaths.length,
      stories: storyPaths.length,
      tests: testPaths.length,
      orphans: orphanPaths.length,
      warnings: discovered.warnings.length,
      verify_paths: verifyConfig.paths.length,
    },
    prompts: promptPaths,
    stories: storyPaths,
    tests: testPaths,
    orphans: orphanPaths,
    verify: {
      test: verifyConfig.test,
      paths: verifyConfig.paths.map(({ id, name, when, needs }) => ({ id, name, when, needs })),
      matched: matchedVerify.map(p => p.id),
      ...(verifyConfig.errors.length ? { errors: verifyConfig.errors } : {}),
    },
    ...(changedMode ? { changed: changedFiles, changed_map: changedMapReport } : {}),
    ...(check ? {
      check: {
        ok: changedMapReport.ok,
        exit_code: changedExitCode,
        drifted: changedMapReport.drifted,
        reminders: changedMapReport.reminders,
      },
    } : {}),
    files: ownership.map(({ path, owner, owners, source, certain, note }) => ({ path, owner, owners, source, certain, note })),
  };
}

function formatFileSection(label, items, { all = false } = {}) {
  if (items.length === 0) return [`${label} (0): none`];
  const lines = [`${label} (${items.length}):`];
  if (all || items.length <= FILES_GROUP_THRESHOLD) {
    for (const item of items) lines.push(`  ${item}`);
    return lines;
  }
  const countsByFolder = new Map();
  for (const item of items) {
    const dir = posix.dirname(item);
    const folder = dir === '.' ? './' : `${dir}/`;
    countsByFolder.set(folder, (countsByFolder.get(folder) ?? 0) + 1);
  }
  for (const [folder, count] of [...countsByFolder.entries()].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))) {
    lines.push(`  ${folder} (${count})`);
  }
  lines.push(`  (run pdd status --files --all or --json for all ${items.length} paths)`);
  return lines;
}

function formatFilesLines(view, { all = false } = {}) {
  const lines = [
    ...formatFileSection('Prompts', view.prompts, { all }),
    ...formatFileSection('Stories', view.stories, { all }),
    ...formatFileSection('Tests', view.tests, { all }),
  ];
  if (view.orphans.length > 0) {
    lines.push(...formatFileSection('Orphans', view.orphans, { all }));
  }
  return lines;
}

function formatStatusLines(view, { check = false } = {}) {
  const c = view.counts;
  const lines = [
    `PDD status: ${c.prompts} prompt${c.prompts === 1 ? '' : 's'}, ${c.stories} Stor${c.stories === 1 ? 'y' : 'ies'}, ${c.tests} test${c.tests === 1 ? '' : 's'}${c.orphans ? `, ${c.orphans} orphan${c.orphans === 1 ? '' : 's'}` : ''}`,
    `Repo init: ${view.has_pdd_block ? `ready (${view.instruction_file})` : 'optional (run pdd init to add the 4-line PDD block)'}`,
  ];
  if (view.verify.paths.length > 0 || view.verify.test || view.verify.errors?.length) {
    lines.push(`Verify paths (pdd.json): ${c.verify_paths} path${c.verify_paths === 1 ? '' : 's'}${view.verify.test ? ` · test: ${view.verify.test}` : ''}`);
  }
  if (view.verify.errors?.length) {
    for (const err of view.verify.errors) lines.push(`  verify config error: ${err}`);
  }
  if (view.verify.paths.length) {
    const shown = view.verify.paths.slice(0, 4).map(p => `${p.id} (${p.name})`).join(', ');
    const more = view.verify.paths.length > 4 ? ` +${view.verify.paths.length - 4} more` : '';
    lines.push(`  paths: ${shown}${more}`);
  }
  if (view.verify.matched.length) {
    lines.push(`Touched verify paths: ${view.verify.matched.join(', ')}`);
  }
  if (view.changed_map) {
    const scopeLabel = view.changed_map.scope?.kind ?? 'working-tree';
    const heading = check ? `pdd status --changed --check (${scopeLabel})` : `pdd status --changed (${scopeLabel})`;
    const mapLines = formatChangedMapText(view.changed_map, heading).replace(/\n$/, '').split('\n');
    lines.push('', ...mapLines);
  } else {
    for (const row of view.files) {
      const label = row.owner ? `${row.owner} (${row.source})` : 'unowned';
      lines.push(`  ${row.path}: ${label}${row.note ? ` — ${row.note}` : ''}`);
    }
  }
  return lines;
}

const epipeGuards = new WeakMap();
function guardEpipe(stream) {
  if (!stream || typeof stream.on !== 'function') return { closed: false };
  let state = epipeGuards.get(stream);
  if (!state) {
    state = { closed: false };
    epipeGuards.set(stream, state);
    // Keep the EPIPE handler attached through async stream drain so `pdd status --files --all | head -1` exits 0 cleanly.
    stream.on('error', err => { if (err?.code === 'EPIPE') { state.closed = true; return; } throw err; });
  }
  state.closed = false;
  return state;
}

export async function runStatus(
  { cwd = process.cwd(), paths = [], files = false, changed = false, from, branch = false, all = false, check = false, json = false } = {},
  ports = {},
) {
  const stdout = ports.stdout ?? process.stdout, stderr = ports.stderr ?? process.stderr;
  const pipeState = guardEpipe(stdout);
  const safeWrite = text => {
    if (pipeState.closed) return false;
    try {
      stdout.write(text);
      return !pipeState.closed;
    } catch (err) {
      if (err?.code === 'EPIPE') { pipeState.closed = true; return false; }
      throw err;
    }
  };
  try {
    const view = await inspectStatus({ cwd, paths, files, changed, from, branch, all, check }, ports);
    if (json) {
      safeWrite(`${JSON.stringify(view)}\n`);
    } else {
      const lines = files ? formatFilesLines(view, { all }) : formatStatusLines(view, { check });
      for (const l of lines) if (!safeWrite(`${l}\n`)) break;
    }
    return view.check?.exit_code ?? 0;
  } catch (error) {
    if (error?.code === 'EPIPE') return 0;
    stderr.write(`${error.message}\n`);
    return error.exitCode ?? 1;
  }
}
