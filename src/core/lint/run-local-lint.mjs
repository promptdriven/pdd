// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

// Unified offline lint core (`runOfflineLintCore`) and CLI handler (`runLocalLint`)
// shared by `pdd lint`, `pdd lint --ai`, and `pdd prove` (0 AI, 0 network, 0 repo writes).
import { execFileSync } from 'node:child_process';
import { realpathSync } from 'node:fs';
import { gitFiles, walkWorkspaceFiles } from '../../shared/git-context.mjs';
import { formatDiagnosticLine } from './diagnostics.mjs';
import { FIXTURE_DIR, resolveLintScope } from './lint-scope.mjs';
import { lintRepoProject } from './project-lint.mjs';
import { runDiffSpotlight } from './test-inventory.mjs';

function resolveGitRootInfo(cwd) {
  try {
    const out = execFileSync('git', ['rev-parse', '--show-toplevel'], {
      cwd,
      encoding: 'utf8',
      stdio: ['ignore', 'pipe', 'ignore'],
      timeout: 10_000,
    }).trim();
    return out ? { root: realpathSync(out), isGitRepo: true } : { root: realpathSync(cwd), isGitRepo: false };
  } catch {
    return { root: realpathSync(cwd), isGitRepo: false };
  }
}

const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;

// Runtime preflight parity: run the injected Runtime client preflight (what `pdd test` refuses locally) and
// map refusals to errors (runtime codes kept) and warnings to `runtime-warning`, one finding per cause.
function collectRuntimePreflightFindings({ root, files, scope, port }) {
  const found = port.findTests({ root, files, excludeFixtureProjects: true });
  const selected = (found?.tests ?? []).filter(test => !FIXTURE_DIR.test(test.path)
    && (scope.fullRepo || scope.scenarios.has(test.path) || scope.stories.has(test.storyPath)));
  if (!selected.length) return [];
  const checked = port.preflight({ root, found, selected, allowMissingInterfaces: true });
  const visible = found.visible instanceof Set ? found.visible : new Set(files);
  const storyOf = new Map(selected.map(test => [test.path, test.storyPath]));
  const causes = new Map();
  const add = (code, severity, text, rowTest, fix) => {
    // The subject is the test (and its Story); a cause is the message without its subject.
    const words = text.split(/[\s(),;:]+/);
    const testPath = rowTest ?? words.find(word => storyOf.has(word)) ?? null;
    const subjects = [testPath, storyOf.get(testPath)].filter(Boolean);
    const named = words.find(word => visible.has(word));
    const filePath = named ?? testPath ?? '.';
    const cause = subjects.reduce((rest, subject) => rest.split(subject).join('<subject>'), text);
    const key = [code, named && !subjects.includes(named) ? named : '', cause].join('\0');
    if (!causes.has(key)) causes.set(key, { filePath, code, severity, text, fix, tests: new Set() });
    if (testPath) causes.get(key).tests.add(testPath);
  };
  for (const row of checked?.rows ?? []) {
    for (const r of row.refusals ?? []) add(r.code || 'preflight-refused', 'error', String(r.message ?? ''), row.test, r.hint);
    for (const w of row.warnings ?? []) add('runtime-warning', 'warn', String(w).replace(/^Warning:\s*/, ''), row.test);
  }
  for (const w of checked?.warnings ?? []) add('runtime-warning', 'warn', String(w).replace(/^Warning:\s*/, ''), null);
  return [...causes.values()].map(c => {
    const tests = [...c.tests].sort();
    const which = tests.length === 1 ? tests[0] : `${tests.length} tests (${tests[0]}, ...)`;
    const stops = c.severity === 'error' && tests.length ? ` pdd test refuses ${which} before it sends anything.`
      : (tests.length > 1 ? ` The same warning applies to ${which}.` : '');
    return {
      filePath: c.filePath,
      line: 1,
      code: c.code,
      category: 'runtime preflight',
      defaultSeverity: c.severity,
      detail: `${c.text}${stops}`,
      ownTest: c.tests.has(c.filePath),
      ...(c.severity === 'error' ? { fix: c.fix || 'Fix the cause named above, then rerun pdd lint' } : {}),
    };
  });
}

export function formatOfflineSummary({ ok, counts, errorCount, warningCount }) {
  const status = ok ? 'Lint OK' : 'Lint FAILED';
  const parts = [
    plural(counts.prompts ?? 0, 'prompt', 'prompts'),
    plural(counts.stories ?? 0, 'Story', 'Stories'),
    plural(counts.tests ?? counts.scenarios ?? 0, 'test', 'tests'),
  ];
  if ((counts.drawings ?? 0) > 0) {
    parts.push(plural(counts.drawings, 'drawing', 'drawings'));
  }
  return `${status}: ${parts.join(', ')} (${plural(errorCount, 'error', 'errors')}, ${plural(warningCount, 'warning', 'warnings')})`;
}

/**
 * Unified offline structural lint core invoked by `pdd lint`, `pdd lint --ai`, and `pdd prove`.
 * Runs 0 network calls, 0 AI calls, and performs 0 filesystem writes.
 */
export function runOfflineLintCore(
  {
    cwd = process.cwd(),
    words = [],
    diff = undefined,
    baseRef = undefined,
    noGit = false,
    includeSvg = true,
    enforceBaseTrust = false,
    requireFullStoryCriteria = false,
    strictBase = false,
    config,
    workspaceRoot,
    workspacePolicy,
  } = {},
  ports = {},
) {
  const isDiffRequested = diff !== undefined && diff !== false;
  if (noGit && isDiffRequested) {
    const msg = 'pdd lint --no-git cannot be used with --diff; --diff requires a Git repository.';
    return {
      ok: false,
      exitCode: 2,
      usageError: msg,
      root: realpathSync(cwd),
      scope: null,
      diff: null,
      project: null,
      counts: { prompts: 0, stories: 0, tests: 0, drawings: 0, scenarios: 0 },
      problems: [msg],
      warnings: [],
      findings: [],
      notes: [],
      summaryLine: msg,
    };
  }
  const gitInfo = noGit ? { root: realpathSync(cwd), isGitRepo: false } : resolveGitRootInfo(cwd);
  const root = gitInfo.root;
  const walkFn = ports.walkWorkspaceFiles ?? walkWorkspaceFiles;
  let repoFiles = [];
  const walkNotes = [];
  try {
    if (Array.isArray(ports.files)) {
      repoFiles = ports.files;
    } else if (noGit || (!gitInfo.isGitRepo && typeof ports.gitFiles !== 'function')) {
      repoFiles = walkFn(root);
      walkNotes.push('Note: no Git file list; linted the files found on disk.');
    } else {
      repoFiles = (ports.gitFiles ?? gitFiles)(root);
    }
  } catch (err) {
    const msg = `Local lint failed to list repository files: ${err?.message || String(err)}. Run inside a Git repository.`;
    return {
      ok: false,
      exitCode: 2,
      usageError: msg,
      root,
      scope: null,
      diff: null,
      project: null,
      counts: { prompts: 0, stories: 0, tests: 0, drawings: 0, scenarios: 0 },
      problems: [msg],
      warnings: [],
      findings: [],
      notes: [],
      summaryLine: msg,
    };
  }

  const resolvedDiffBase = typeof diff === 'string' && diff.trim()
    ? diff.trim()
    : (typeof baseRef === 'string' && baseRef.trim() ? baseRef.trim() : undefined);
  const targetWords = Array.isArray(words) ? words : [];

  // 1. In --diff mode, resolve base & compute Git diff FIRST.
  let diffResult = null;
  if (isDiffRequested) {
    diffResult = (ports.runDiffSpotlight ?? runDiffSpotlight)({
      cwd: root,
      baseRef: resolvedDiffBase,
      strictBase,
    });
    if (diffResult && diffResult.baseAvailable === false) {
      if (diffResult.invalidExplicitBase || diffResult.notGit) {
        const msg = diffResult.baseError || `Invalid --diff base ref "${resolvedDiffBase}".`;
        return {
          ok: false,
          exitCode: 2,
          usageError: msg,
          root,
          scope: null,
          diff: diffResult,
          project: null,
          counts: { prompts: 0, stories: 0, tests: 0, drawings: 0, scenarios: 0 },
          problems: [msg],
          warnings: [],
          findings: [],
          notes: [],
          summaryLine: msg,
        };
      }
      const problems = diffResult.errors.map(e => e.formatted);
      const counts = { prompts: 0, stories: 0, tests: 0, drawings: 0, scenarios: 0 };
      const summaryLine = formatOfflineSummary({ ok: false, counts, errorCount: problems.length, warningCount: 0 });
      return {
        ok: false,
        exitCode: 1,
        usageError: null,
        root,
        scope: null,
        diff: diffResult,
        project: null,
        counts,
        problems,
        warnings: [],
        findings: [],
        notes: [],
        summaryLine,
      };
    }
  }

  // 2. Build ONE upfront LintScope separating full-repo lookup index from reporting scope.
  const scope = resolveLintScope({
    root,
    cwd,
    files: repoFiles,
    words: targetWords,
    diffEntries: targetWords.length === 0 && diffResult && Array.isArray(diffResult.changedEntries) ? diffResult.changedEntries : null,
    touchedFiles: targetWords.length === 0 && diffResult && !Array.isArray(diffResult.changedEntries) && Array.isArray(diffResult.touchedFiles) ? diffResult.touchedFiles : null,
    extraDeletedPaths: targetWords.length > 0 && diffResult && Array.isArray(diffResult.deletedPaths) ? diffResult.deletedPaths : null,
    workspaceRoot,
    workspacePolicy,
  });

  if (scope.unmatched.length > 0) {
    const problems = scope.unmatched.map(w => `No prompt, Story, or test matched "${w}". Run \`pdd status --files\` to list available Stories and prompts.`);
    const summaryLine = `Lint FAILED: ${problems.length} unmatched target${problems.length === 1 ? '' : 's'} (0 AI calls, 0 network calls)`;
    return {
      ok: false,
      exitCode: 2,
      usageError: problems.join('\n'),
      unmatched: scope.unmatched,
      root,
      scope,
      diff: diffResult,
      project: null,
      counts: { prompts: 0, stories: 0, tests: 0, drawings: 0, scenarios: 0 },
      problems,
      warnings: [],
      findings: [],
      notes: [],
      summaryLine,
    };
  }

  // Combined `--diff` + explicit targets: re-run diff spotlight scoped strictly to the resolved target closure.
  if (isDiffRequested && targetWords.length > 0) {
    const scopePaths = new Set([
      ...scope.directFiles,
      ...scope.prompts,
      ...scope.stories,
      ...scope.scenarios,
      ...scope.codeFiles,
      ...scope.testFiles,
      ...scope.appMaps,
    ]);
    diffResult = (ports.runDiffSpotlight ?? runDiffSpotlight)({
      cwd: root,
      baseRef: resolvedDiffBase,
      filterPaths: scopePaths,
      strictBase,
    });
  }

  if (!scope.caches) {
    scope.caches = { promptCache: new Map(), headCache: new Map(), fullCache: new Map() };
  }

  // 3. Run unified deterministic project lint (includes coded `.ui.svg`, compact-scenario-compile, invalid-json, file-not-utf8, conflict-marker).
  const project = lintRepoProject({
    root,
    files: scope.effectiveFiles,
    scope,
    config,
    workspaceRoot,
    workspacePolicy,
    enforceBaseTrust,
    trustBaseRef: resolvedDiffBase,
    requireFullStoryCriteria,
    includeSvg,
  });

  // 4. Merge `--diff` findings respecting `lint.rules` / `lint.disable` and avoiding duplicate conflict-marker findings.
  const disabled = project.effectiveDisabled ?? new Set();
  const severities = project.effectiveSeverities ?? new Map();
  const conflictLocs = new Set(
    project.findings
      .filter(f => f.code === 'conflict-marker')
      .map(f => `${f.path}:${f.line}`),
  );
  const extraProblems = [];
  const extraWarnings = [];
  const extraFindings = [];
  for (const err of diffResult?.errors ?? []) {
    if (err.code === 'diff-conflict-marker' && conflictLocs.has(`${err.path}:${err.line}`)) continue;
    if (disabled.has(err.code) || (err.code === 'diff-conflict-marker' && disabled.has('conflict-marker'))) continue;
    const sev = severities.get(err.code)
      ?? (err.code === 'diff-conflict-marker' ? severities.get('conflict-marker') : undefined)
      ?? 'error';
    if (sev === 'off') continue;
    const formatted = sev === 'warn' ? err.formatted.replace(/^Error:/, 'Warning:') : err.formatted;
    extraFindings.push({
      path: err.path,
      line: err.line,
      code: err.code,
      category: 'diff gate',
      severity: sev,
      message: formatted,
      formatted,
    });
    if (sev === 'error') extraProblems.push(formatted);
    else extraWarnings.push(formatted);
  }

  // 5. Runtime preflight parity through the injected port (only plain `pdd lint` supplies it).
  const preflightNotes = [];
  const loadError = ports.runtimePreflightLoadError;
  if (loadError !== undefined) {
    preflightNotes.push(`Note: runtime preflight unavailable: ${loadError?.message || String(loadError)}`);
  }
  if (ports.runtimePreflight) {
    const raw = collectRuntimePreflightFindings({ root, files: repoFiles, scope, port: ports.runtimePreflight });
    const offlineErrorPaths = new Set(project.findings.filter(f => f.severity === 'error').map(f => f.path));
    for (const item of raw) {
      if (disabled.has(item.code) || (item.ownTest && item.defaultSeverity === 'error' && offlineErrorPaths.has(item.filePath))) continue;
      const sev = severities.get(item.code) ?? item.defaultSeverity;
      if (sev === 'off') continue;
      const formatted = formatDiagnosticLine(item, sev);
      extraFindings.push({ path: item.filePath, line: item.line, code: item.code, category: item.category, severity: sev, message: item.detail, formatted });
      if (sev === 'error') extraProblems.push(formatted);
      else extraWarnings.push(formatted);
    }
  }

  const problems = [...project.errors, ...extraProblems];
  const warnings = [...new Set([...project.warnings, ...extraWarnings])];
  const findings = [...project.findings, ...extraFindings];
  const notes = [
    ...walkNotes,
    ...(project.notes ?? []),
    ...(diffResult?.note ? [diffResult.note] : []),
    ...preflightNotes,
  ];
  const exitCode = problems.length > 0 ? 1 : 0;
  const ok = exitCode === 0;
  const counts = {
    prompts: project.counts?.prompts ?? 0,
    stories: project.counts?.stories ?? 0,
    tests: project.counts?.tests ?? project.counts?.scenarios ?? 0,
    drawings: project.counts?.drawings ?? 0,
    scenarios: project.counts?.tests ?? project.counts?.scenarios ?? 0,
  };
  const summaryLine = formatOfflineSummary({ ok, counts, errorCount: problems.length, warningCount: warnings.length });

  return {
    ok,
    exitCode,
    usageError: null,
    root,
    scope,
    diff: diffResult,
    project,
    counts,
    problems,
    warnings,
    findings,
    notes,
    summaryLine,
  };
}

/**
 * Run deterministic offline PDD lint with 0 network calls, 0 AI calls, and 0 repo writes.
 */
export function runLocalLint(
  {
    cwd = process.cwd(),
    words = [],
    json = false,
    metrics = false,
    diff = undefined,
    baseRef = undefined,
    noGit = false,
    includeSvg = true,
    enforceBaseTrust = false,
    config,
    workspaceRoot,
    workspacePolicy,
  } = {},
  ports = {},
) {
  const stdout = ports.stdout ?? process.stdout;
  const stderr = ports.stderr ?? process.stderr;

  const core = runOfflineLintCore(
    {
      cwd,
      words,
      diff,
      baseRef,
      noGit,
      includeSvg,
      enforceBaseTrust,
      config,
      workspaceRoot,
      workspacePolicy,
    },
    ports,
  );

  if (core.exitCode === 2) {
    if (json) {
      stdout.write(`${JSON.stringify({
        schema_version: 'pdd.local-lint.v1',
        ok: false,
        exit_code: 2,
        local_only: true,
        summary_line: core.summaryLine,
        counts: core.counts,
        problems: core.problems,
        ...(core.unmatched ? { unmatched: core.unmatched } : {}),
        warnings: [],
        findings: [],
      }, null, 2)}\n`);
    } else {
      for (const p of core.problems) stderr.write(`${p}\n`);
    }
    return 2;
  }

  const payload = {
    schema_version: 'pdd.local-lint.v1',
    ok: core.ok,
    exit_code: core.exitCode,
    local_only: true,
    summary_line: core.summaryLine,
    counts: core.counts,
    ...(metrics ? { metrics: { prompts: core.project?.promptMetrics ?? [] } } : {}),
    problems: core.problems,
    warnings: core.warnings,
    findings: core.findings,
    ...(core.notes.length ? { notes: core.notes } : {}),
    ...(core.diff ? { diff: core.diff } : {}),
  };

  if (json) {
    stdout.write(`${JSON.stringify(payload, null, 2)}\n`);
    return core.exitCode;
  }

  for (const note of core.notes) stdout.write(`${note}\n`);
  for (const warn of core.warnings) stdout.write(`${warn}\n`);
  for (const err of core.problems) stderr.write(`${err}\n`);
  stdout.write(`${core.summaryLine}\n`);
  return core.exitCode;
}
