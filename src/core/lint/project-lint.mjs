// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

// Single-pass unified offline structural PDD lint core (Layer-1 Core: ZERO autopilot/, ZERO runtime-seam/).
import { spawnSync } from 'node:child_process';
import { realpathSync } from 'node:fs';
import { posix } from 'node:path';
import { findTestPromptViolations, headerEntries, isTestOwnedPath, resolveOwners } from '../../file-owner.mjs';
import { auditProductPlan } from '../../product-documents.mjs';
import { parseExactScenarioJson } from '../../scenario-compile.mjs';
import { isLintableStoryPath, lintStory } from '../../story-lint.mjs';
import { collectSvgLayoutFindings } from '../../svg-layout.mjs';
import { gitFiles, walkWorkspaceFiles } from '../../shared/git-context.mjs';
import { isSecretPath } from '../../shared/safe-read.mjs';
import { NON_SCENARIO_JSON_NAME_RE, ROOT_TEST_SCENARIO_JSON_RE, TEST_SCENARIO_JSON_RE, looksLikePddScenarioText } from '../../shared/test-paths.mjs';
import { workspace } from '../../shared/workspace-policy.mjs';
import {
  HEAD_BYTES,
  canonicalRepoPath,
  formatDiagnosticLine,
  formatTeachingDetail,
  readSafeHeadUtf8,
  readSafeUtf8,
  readSafeUtf8Detailed,
} from './diagnostics.mjs';
import {
  APP_MAP_PATH_RE,
  EXAMPLE_DIR,
  FIXTURE_DIR,
  extractBoundModules,
  isEligibleProductionCodeFile,
  scenarioPromptRefs,
} from './lint-scope.mjs';
import { loadBaseTrustedLintOverrides, loadProjectLintConfig } from './project-config.mjs';
import {
  collectConflictMarkerFindings,
  collectInterfaceStalenessFindings,
  collectMarkdownIntegrityFindings,
  collectPromptDependencyFindings,
  collectPromptStructureFindings,
} from './prompt-rules.mjs';
import { collectScenarioCompileFindings } from './scenario-compile-lint.mjs';
import { DEFAULT_SCENARIO_MAX_STEPS, DEFAULT_SCENARIO_MAX_WORLD_BYTES, collectScenarioHygieneFindings } from './scenario-hygiene.mjs';
import { collectStoryUnboundCriteriaFindings, isCandidateScenarioJson } from './story-criteria-parity.mjs';

const NON_SUPPRESSIBLE_CONFIG_CODES = new Set(['lint-config-invalid', 'lint-config-untrusted']);

function discoverHeaderCandidates(realRoot, scopedFiles, scopedSet, { allowGitGrep = true } = {}) {
  if (allowGitGrep) {
    const res = spawnSync(
      'git',
      ['grep', '-I', '-l', '-z', '--untracked', '-e', 'Prompt: ', '-e', 'Generated from '],
      { cwd: realRoot, maxBuffer: 16 * 1024 * 1024, stdio: ['ignore', 'pipe', 'ignore'], timeout: 10_000 },
    );
    if (!res.error && (res.status === 0 || res.status === 1) && res.stdout) {
      const matched = res.stdout.toString('utf8').split('\0').filter(Boolean);
      return [...new Set(matched)]
        .filter(p => scopedSet.has(p) && isEligibleProductionCodeFile(p))
        .sort();
    }
  }
  return scopedFiles.filter(isEligibleProductionCodeFile);
}

function buildPairedStorySet(scopedFiles, readFile) {
  const byStem = new Map();
  for (const rel of scopedFiles) {
    if (!isLintableStoryPath(rel)) continue;
    const stem = posix.basename(rel).replace(/\.md$/i, '');
    if (!byStem.has(stem)) byStem.set(stem, []);
    byStem.get(stem).push(rel);
  }
  const paired = new Set();
  for (const sc of scopedFiles.filter(isCandidateScenarioJson)) {
    const fileName = posix.basename(sc);
    if (NON_SCENARIO_JSON_NAME_RE.test(fileName)) continue;
    const base = fileName.replace(/\.json$/i, '');
    if (base === 'cases' || base.endsWith('-cases')) continue;
    const raw = readFile(sc);
    let doc = null;
    if (typeof raw === 'string') {
      try { doc = JSON.parse(raw); } catch { doc = null; }
    }
    if (doc && (Array.isArray(doc.cases) || String(doc.schema_version ?? '').startsWith('pdd.native-cases.'))) continue;
    if (typeof doc?.story_path === 'string' && doc.story_path.trim()) {
      paired.add(doc.story_path.trim().replace(/^\.\//, ''));
      continue;
    }
    const owners = byStem.has(base) ? [base] : [];
    for (let at = base.lastIndexOf('.'); at > 0; at = base.lastIndexOf('.', at - 1)) {
      if (byStem.has(base.slice(0, at))) owners.push(base.slice(0, at));
    }
    if (owners.length === 1 && (byStem.get(owners[0]) ?? []).length === 1) {
      paired.add(byStem.get(owners[0])[0]);
    }
  }
  return paired;
}

function resolveTargetStories({ realRoot, scopedFiles, scopedSet, promptPaths, tests, targetPrompts }) {
  if (promptPaths === undefined && tests === undefined) return scopedFiles.filter(isLintableStoryPath);
  const byStem = new Map();
  for (const f of scopedFiles) {
    if (!isLintableStoryPath(f)) continue;
    const stem = posix.basename(f).replace(/\.md$/i, '');
    if (!byStem.has(stem)) byStem.set(stem, []);
    byStem.get(stem).push(f);
  }
  const inferStory = (doc, scenarioPath) => {
    if (typeof doc?.story_path === 'string' && doc.story_path.trim()) return doc.story_path.trim().replace(/^\.\//, '');
    if (!doc || typeof doc !== 'object' || Array.isArray(doc)) return null;
    const base = posix.basename(scenarioPath, '.json');
    const owners = byStem.has(base) ? [base] : [];
    for (let at = base.lastIndexOf('.'); at > 0; at = base.lastIndexOf('.', at - 1)) if (byStem.has(base.slice(0, at))) owners.push(base.slice(0, at));
    return owners.length === 1 && (byStem.get(owners[0]) ?? []).length === 1 ? byStem.get(owners[0])[0] : null;
  };
  const candidates = new Set();
  if (Array.isArray(tests)) {
    for (const entry of tests) {
      if (entry && typeof entry === 'object' && typeof entry.storyPath === 'string') candidates.add(entry.storyPath.replace(/^\.\//, ''));
      const tPath = typeof entry === 'string' ? entry.replace(/^\.\//, '') : entry?.path?.replace(/^\.\//, '');
      if (!tPath || !scopedSet.has(tPath)) continue;
      if (isLintableStoryPath(tPath)) candidates.add(tPath);
      else if (tPath.endsWith('.json')) {
        const raw = readSafeUtf8(realRoot, tPath);
        if (raw) try { const s = inferStory(JSON.parse(raw), tPath); if (s) candidates.add(s); } catch {}
      }
    }
  } else if (Array.isArray(promptPaths) && targetPrompts.length > 0) {
    const pSet = new Set(targetPrompts);
    for (const sc of scopedFiles.filter(p => ROOT_TEST_SCENARIO_JSON_RE.test(p))) {
      const raw = readSafeUtf8(realRoot, sc);
      if (!raw) continue;
      try { const doc = JSON.parse(raw), s = inferStory(doc, sc); if (s && scenarioPromptRefs(doc).some(r => pSet.has(r))) candidates.add(s); } catch {}
    }
  }
  return [...candidates].filter(p => scopedSet.has(p) && isLintableStoryPath(p)).sort();
}

export function lintRepoProject({
  root,
  files,
  promptPaths,
  tests,
  scope,
  config,
  workspaceRoot,
  workspacePolicy,
  trustBaseRef,
  enforceBaseTrust = false,
  requireFullStoryCriteria = false,
  includeSvg = true,
} = {}) {
  const empty = {
    ok: true,
    configured: false,
    warnings: [],
    errors: [],
    findings: [],
    notes: [],
    untrustedConfigOverrides: [],
    counts: { prompts: 0, stories: 0, tests: 0, drawings: 0, scenarios: 0 },
  };
  if (!root || typeof root !== 'string') return empty;
  let realRoot, policy;
  try {
    realRoot = realpathSync(root);
    policy = workspacePolicy ?? workspace.policy({ root: typeof workspaceRoot === 'string' && workspaceRoot.trim() ? realpathSync(workspaceRoot) : realRoot });
  } catch { return empty; }

  const hasCustomFiles = Array.isArray(files) && !scope;
  let rawFiles;
  try {
    rawFiles = Array.isArray(files)
      ? files
      : (Array.isArray(scope?.effectiveFiles) ? scope.effectiveFiles : (() => {
        try { return gitFiles(realRoot); } catch { return walkWorkspaceFiles(realRoot); }
      })());
  } catch { return empty; }

  const lintConfig = loadProjectLintConfig(config !== undefined ? config : realRoot);
  let effectiveDisabled = new Set(lintConfig.disabledRules);
  let effectiveSeverities = new Map(lintConfig.ruleSeverities);
  let effectiveScenarioConfig = {
    maxSteps: lintConfig.scenarioConfig?.maxSteps ?? DEFAULT_SCENARIO_MAX_STEPS,
    maxWorldBytes: lintConfig.scenarioConfig?.maxWorldBytes ?? DEFAULT_SCENARIO_MAX_WORLD_BYTES,
  };
  const untrustedConfigOverrides = [];
  if (config === undefined && enforceBaseTrust) {
    const baseTrusted = loadBaseTrustedLintOverrides(realRoot, { baseRef: trustBaseRef });
    effectiveDisabled = new Set(baseTrusted.disabledRules);
    effectiveSeverities = new Map(baseTrusted.ruleSeverities);
    const baseMaxSteps = baseTrusted.scenarioConfig?.maxSteps ?? DEFAULT_SCENARIO_MAX_STEPS;
    const baseMaxWorldBytes = baseTrusted.scenarioConfig?.maxWorldBytes ?? DEFAULT_SCENARIO_MAX_WORLD_BYTES;
    if (effectiveScenarioConfig.maxSteps > baseMaxSteps) {
      untrustedConfigOverrides.push('lint.scenario.max_steps');
      effectiveScenarioConfig.maxSteps = baseMaxSteps;
    }
    if (effectiveScenarioConfig.maxWorldBytes > baseMaxWorldBytes) {
      untrustedConfigOverrides.push('lint.scenario.max_world_bytes');
      effectiveScenarioConfig.maxWorldBytes = baseMaxWorldBytes;
    }
    for (const id of lintConfig.disabledRules) {
      if (!baseTrusted.disabledRules.has(id)) {
        untrustedConfigOverrides.push(`${id} (disable)`);
      }
    }
    for (const [id, wtSev] of lintConfig.ruleSeverities.entries()) {
      const baseSev = baseTrusted.ruleSeverities.get(id);
      if (wtSev === 'error') {
        effectiveSeverities.set(id, 'error');
        effectiveDisabled.delete(id);
      } else if (wtSev === 'off') {
        if (baseSev !== 'off' && !baseTrusted.disabledRules.has(id)) {
          if (!untrustedConfigOverrides.includes(`${id} (disable)`)) untrustedConfigOverrides.push(`${id}: off`);
        }
      } else if (wtSev === 'warn') {
        if (baseSev === 'warn' || baseSev === 'off') {
          effectiveSeverities.set(id, 'warn');
          effectiveDisabled.delete(id);
        } else {
          untrustedConfigOverrides.push(`${id}: warn`);
        }
      }
    }
  }

  const hasExplicitScope = Boolean(scope && scope.fullRepo === false);
  const allowedFiles = [...new Set(rawFiles)].filter(p => canonicalRepoPath(p) && !isSecretPath(p) && workspace.allows(policy, p)).sort();
  const allowedSet = new Set(allowedFiles);
  const selectedInputs = [
    ...(Array.isArray(promptPaths) ? promptPaths : []).filter(p => typeof p === 'string').map(p => p.replace(/^\.\//, '')),
    ...(Array.isArray(tests) ? tests : []).map(t => (typeof t === 'string' ? t : t?.path)).filter(p => typeof p === 'string').map(p => p.replace(/^\.\//, '')),
    ...(hasExplicitScope ? [...scope.directFiles, ...(scope.deletedOrRenamedOldPaths ?? [])] : []),
  ];
  const scopedFiles = selectedInputs.some(p => FIXTURE_DIR.test(p)) ? allowedFiles : allowedFiles.filter(p => !FIXTURE_DIR.test(p));
  const scopedSet = new Set(scopedFiles);

  const allPrompts = scopedFiles.filter(p => p.endsWith('.prompt.md'));
  const allPromptSet = new Set(allPrompts);
  const promptCache = scope?.caches?.promptCache ?? new Map();
  const headCache = scope?.caches?.headCache ?? new Map();
  const fullCache = scope?.caches?.fullCache ?? new Map();
  const detailedCache = new Map();
  const verifiedDirs = new Set();
  const readDetailed = p => {
    if (detailedCache.has(p)) return detailedCache.get(p);
    const res = readSafeUtf8Detailed(realRoot, p, undefined, verifiedDirs);
    detailedCache.set(p, res);
    if (res.status === 'ok') {
      if (p.endsWith('.prompt.md')) promptCache.set(p, res.text);
      else fullCache.set(p, res.text);
    }
    return res;
  };
  const getPrompt = p => {
    if (promptCache.has(p)) return promptCache.get(p);
    const res = readDetailed(p);
    const val = res.status === 'ok' ? res.text : null;
    promptCache.set(p, val);
    return val;
  };
  const getHead = p => (headCache.has(p) ? headCache.get(p) : (headCache.set(p, readSafeHeadUtf8(realRoot, p, HEAD_BYTES + 1, verifiedDirs)), headCache.get(p)));
  const getFull = p => {
    if (fullCache.has(p)) return fullCache.get(p);
    const res = readDetailed(p);
    const val = res.status === 'ok' ? res.text : null;
    fullCache.set(p, val);
    return val;
  };

  const rawFindings = [
    ...(lintConfig.jsonErrors ?? []).map(err => ({ ...err, defaultSeverity: 'error' })),
    ...lintConfig.configErrors.map(err => ({ ...err, defaultSeverity: 'error' })),
  ];
  if (untrustedConfigOverrides.length > 0) {
    rawFindings.push({
      filePath: 'pdd.json',
      line: 1,
      order: 0,
      code: 'lint-config-untrusted',
      category: 'lint config',
      defaultSeverity: 'warn',
      detail: formatTeachingDetail({
        invariant: `Working-tree/branch lint overrides (${untrustedConfigOverrides.join(', ')}) are not yet trusted on merge base and were ignored`,
        fix: 'Fix the underlying lint errors instead of disabling or weakening lint rules in pdd.json',
        rerun: 'pdd prove',
      }),
    });
  }

  // Unified `invalid-json` check for `pdd-bindings.json` when present.
  const rawBindings = scopedSet.has('pdd-bindings.json') ? getFull('pdd-bindings.json') : null;
  if (typeof rawBindings === 'string') {
    const checkBindings = !hasExplicitScope || scope.directFiles.has('pdd-bindings.json');
    if (checkBindings) {
      try { JSON.parse(rawBindings); } catch {
        rawFindings.push({
          filePath: 'pdd-bindings.json',
          line: 1,
          order: 0,
          code: 'invalid-json',
          category: 'json syntax',
          defaultSeverity: 'error',
          detail: formatTeachingDetail({
            invariant: 'pdd-bindings.json contains invalid JSON',
            fix: 'Repair the JSON syntax in pdd-bindings.json',
            rerun: 'pdd lint',
          }),
        });
      }
    }
  }

  // Polyglot `broken-prompt-header` discovery via `git grep -I -l -z --untracked` (with head-scan fallback).
  const headerCandidatePaths = discoverHeaderCandidates(realRoot, scopedFiles, scopedSet, { allowGitGrep: !hasCustomFiles });
  const ownedByPrompt = new Map(), ownersByCode = new Map(), heads = [], brokenHeaderCandidates = [];
  const boundModulePaths = [...new Set(
    extractBoundModules(rawBindings)
      .map(e => e.module)
      .filter(m => scopedSet.has(m) && !isTestOwnedPath(m) && !m.endsWith('.prompt.md')),
  )];
  const headerCandSet = new Set(headerCandidatePaths);
  const extraBoundPaths = boundModulePaths.filter(m => !headerCandSet.has(m));

  for (const codePath of headerCandidatePaths) {
    const head = getHead(codePath);
    heads.push({ path: codePath, content: head });
    if (typeof head !== 'string') continue;
    for (const entry of headerEntries(head)) {
      if (!allowedSet.has(entry.prompt)) {
        const line = Math.max(1, head.split(/\r?\n/).findIndex(l => l.includes(entry.prompt)) + 1);
        brokenHeaderCandidates.push({ codePath, line, prompt: entry.prompt });
      }
    }
  }
  for (const extraPath of extraBoundPaths) {
    heads.push({ path: extraPath, content: getHead(extraPath) });
  }

  const ownershipPaths = extraBoundPaths.length ? [...headerCandidatePaths, ...extraBoundPaths].sort() : headerCandidatePaths;
  const duplicateOwnerRows = [];
  if (allPrompts.length && ownershipPaths.length) {
    const promptRows = allPrompts.map(p => ({ path: p, content: getPrompt(p) })).filter(r => typeof r.content === 'string');
    for (const row of resolveOwners({ paths: ownershipPaths, allPaths: scopedFiles, bindings: rawBindings, heads, prompts: promptRows }).files) {
      if (!row.owners.length) continue;
      ownersByCode.set(row.path, row.owners);
      for (const o of row.owners) { if (!ownedByPrompt.has(o)) ownedByPrompt.set(o, []); ownedByPrompt.get(o).push(row.path); }
      const validOwners = [...new Set(row.owners.filter(o => allPromptSet.has(o)))].sort();
      if (validOwners.length >= 2) duplicateOwnerRows.push({ path: row.path, owners: validOwners });
    }
  }

  const isLegacyScoped = !hasExplicitScope && (promptPaths !== undefined || tests !== undefined);
  const isReportingScoped = hasExplicitScope || isLegacyScoped;

  const targetPrompts = hasExplicitScope
    ? [...scope.prompts].filter(p => scopedSet.has(p) && p.endsWith('.prompt.md')).sort()
    : (Array.isArray(promptPaths)
      ? [...new Set(promptPaths.filter(p => typeof p === 'string').map(p => p.replace(/^\.\//, '')).filter(p => scopedSet.has(p) && p.endsWith('.prompt.md')))].sort()
      : allPrompts);
  const targetPromptSet = new Set(targetPrompts);

  const reportCodeSet = hasExplicitScope
    ? new Set([...scope.codeFiles, ...[...scope.directFiles].filter(p => isEligibleProductionCodeFile(p))])
    : (isLegacyScoped
      ? new Set(ownershipPaths.filter(p => (ownersByCode.get(p) ?? []).some(o => targetPromptSet.has(o))))
      : null);

  for (const { codePath, line, prompt } of brokenHeaderCandidates) {
    if (reportCodeSet && !reportCodeSet.has(codePath)) continue;
    rawFindings.push({
      filePath: codePath,
      line,
      order: 1,
      code: 'broken-prompt-header',
      category: 'prompt ownership',
      defaultSeverity: 'error',
      detail: formatTeachingDetail({
        invariant: `Prompt header in ${codePath} references "${prompt}", which does not exist as a Git-visible file`,
        fix: `Update the \`Prompt:\` / \`Generated from\` header in ${codePath}:${line} to an existing .prompt.md path or remove it`,
        rerun: 'pdd lint',
      }),
    });
  }

  for (const dup of duplicateOwnerRows) {
    if (reportCodeSet && !reportCodeSet.has(dup.path) && !dup.owners.some(o => targetPromptSet.has(o))) continue;
    rawFindings.push({
      filePath: dup.path,
      line: 1,
      order: 2,
      code: 'duplicate-owner',
      category: 'prompt ownership',
      defaultSeverity: 'warn',
      detail: formatTeachingDetail({
        invariant: `${dup.path} is explicitly owned by ${dup.owners.length} prompts (${dup.owners.join(', ')}); one prompt should own each file`,
        fix: `Keep a single owning prompt for ${dup.path} by removing duplicate Prompt headers or pdd-bindings.json entries`,
        rerun: 'pdd lint',
      }),
    });
  }

  if (targetPrompts.length) {
    const check = findTestPromptViolations({ root: realRoot, promptPaths: targetPrompts, checkPaths: [], includeProse: true }, {
      files: () => scopedFiles,
      read: (p, lim) => { const t = p.endsWith('.prompt.md') ? getPrompt(p) : (lim <= HEAD_BYTES + 1 ? getHead(p) : getFull(p)); return typeof t === 'string' ? Buffer.from(t, 'utf8') : null; },
    });
    for (const v of check.violations) {
      rawFindings.push({
        filePath: v.prompt,
        line: 1,
        order: 1,
        code: 'misplaced-test-prompt',
        category: 'prompt ownership',
        defaultSeverity: 'warn',
        detail: `${v.message.replace(/^Error:\s*/i, '')} Prompts own production modules, not test files.`,
        fix: v.kind === 'test-prompt-path' ? `Delete ${v.prompt} and keep test assertions in native test files` : `Remove test-file ownership (${v.targets.join(', ')}) from ${v.prompt}`,
      });
    }
    rawFindings.push(...collectPromptDependencyFindings({ targetPrompts, allVisibleFiles: allowedFiles, getPromptText: getPrompt, realRoot, appearanceCheckedSeparately: includeSvg }));
  }

  for (const promptPath of targetPrompts) {
    const det = readDetailed(promptPath);
    if (det.status === 'not-utf8') {
      rawFindings.push({
        filePath: promptPath,
        line: 1,
        order: 0,
        code: 'file-not-utf8',
        category: 'encoding',
        defaultSeverity: 'error',
        detail: formatTeachingDetail({
          invariant: `${promptPath} is not valid UTF-8 text (contains NUL bytes or UTF-16 encoding)`,
          fix: `Re-save ${promptPath} as UTF-8 without NUL bytes`,
          rerun: 'pdd lint',
        }),
      });
      continue;
    }
    if (det.status !== 'ok') continue;
    const content = det.text;
    rawFindings.push(
      ...collectConflictMarkerFindings(content, { path: promptPath }),
      ...collectMarkdownIntegrityFindings(content, { path: promptPath }),
      ...collectPromptStructureFindings(content, { path: promptPath }),
      ...collectInterfaceStalenessFindings(content, { path: promptPath }),
    );
  }

  const storiesWithScenarios = buildPairedStorySet(scopedFiles, getFull);
  const targetStories = hasExplicitScope
    ? [...scope.stories].filter(p => scopedSet.has(p) && isLintableStoryPath(p)).sort()
    : resolveTargetStories({ realRoot, scopedFiles, scopedSet, promptPaths, tests, targetPrompts });
  for (const storyPath of targetStories) {
    const det = readDetailed(storyPath);
    if (det.status === 'not-utf8') {
      rawFindings.push({
        filePath: storyPath,
        line: 1,
        order: 0,
        code: 'file-not-utf8',
        category: 'encoding',
        defaultSeverity: 'error',
        detail: formatTeachingDetail({
          invariant: `${storyPath} is not valid UTF-8 text (contains NUL bytes or UTF-16 encoding)`,
          fix: `Re-save ${storyPath} as UTF-8 without NUL bytes`,
          rerun: 'pdd lint',
        }),
      });
      continue;
    }
    if (det.status !== 'ok') continue;
    const content = det.text;
    rawFindings.push(
      ...collectConflictMarkerFindings(content, { path: storyPath }),
      ...collectMarkdownIntegrityFindings(content, { path: storyPath }),
    );
    const hasPairedScenario = storiesWithScenarios.has(storyPath);
    for (const problem of lintStory(content, { path: storyPath, criteriaHygiene: true, hasPairedScenario }).problems) {
      rawFindings.push({
        filePath: storyPath,
        line: problem.line,
        order: 10,
        code: problem.code,
        category: 'Story hygiene',
        defaultSeverity: problem.severity ?? (problem.code === 'story-missing-criteria' ? 'error' : 'warn'),
        detail: problem.message,
        fix: problem.fix || `Update ${storyPath}:${problem.line} to satisfy Story hygiene rule "${problem.code}" (see \`pdd help prompting\`)`,
      });
    }
  }
  if (targetStories.length) {
    rawFindings.push(...collectStoryUnboundCriteriaFindings({
      realRoot,
      storyPaths: targetStories,
      scopedFiles,
      readFile: getFull,
      allowExplicitSubset: !requireFullStoryCriteria,
    }));
  }

  const targetScenarios = hasExplicitScope
    ? [...scope.scenarios].filter(p => scopedSet.has(p)).sort()
    : (Array.isArray(tests)
      ? [...new Set(tests.map(t => (typeof t === 'string' ? t : t?.path)).filter(p => typeof p === 'string' && p.endsWith('.json')).map(p => p.replace(/^\.\//, '')).filter(p => scopedSet.has(p)))].sort()
      : (Array.isArray(promptPaths)
        ? scopedFiles.filter(p => TEST_SCENARIO_JSON_RE.test(p)).filter(sc => {
            const raw = getFull(sc);
            if (!raw) return false;
            try { return scenarioPromptRefs(JSON.parse(raw)).some(r => targetPromptSet.has(r)); } catch { return false; }
          })
        : scopedFiles.filter(isCandidateScenarioJson)));

  // Unified `invalid-json` for candidate scenario JSONs and app-map JSONs when present.
  for (const sc of targetScenarios) {
    if (!isCandidateScenarioJson(sc)) continue;
    const raw = getFull(sc);
    if (typeof raw !== 'string') continue;
    try {
      parseExactScenarioJson(raw);
    } catch {
      rawFindings.push({
        filePath: sc,
        line: 1,
        order: 0,
        code: 'invalid-json',
        category: 'json syntax',
        defaultSeverity: 'error',
        detail: formatTeachingDetail({
          invariant: `${sc} contains invalid JSON`,
          fix: `Repair the JSON syntax in ${sc}`,
          rerun: 'pdd lint',
        }),
      });
    }
  }

  if (targetScenarios.length) {
    rawFindings.push(
      ...collectScenarioCompileFindings({ realRoot, scenarioPaths: targetScenarios, scopedFiles, readFile: getFull }),
      ...collectScenarioHygieneFindings({ realRoot, scenarioPaths: targetScenarios, readFile: getFull, scenarioConfig: effectiveScenarioConfig }),
    );
  }

  const appMapCandidates = new Set(
    hasExplicitScope
      ? [...(scope.appMaps ?? [])]
      : (Array.isArray(tests)
        ? tests.map(t => (typeof t === 'string' ? t : t?.path)).filter(p => typeof p === 'string' && APP_MAP_PATH_RE.test(p.replace(/^\.\//, ''))).map(p => p.replace(/^\.\//, ''))
        : (Array.isArray(promptPaths) ? [] : scopedFiles.filter(p => APP_MAP_PATH_RE.test(p)))),
  );
  for (const sc of targetScenarios) {
    const raw = getFull(sc);
    if (!raw) continue;
    try {
      const doc = JSON.parse(raw);
      for (const ref of Array.isArray(doc?.app_maps) ? doc.app_maps : []) {
        if (typeof ref === 'string' && ref.trim()) {
          const norm = ref.trim().replace(/^\.\//, '');
          if (scopedSet.has(norm)) appMapCandidates.add(norm);
        }
      }
    } catch {}
  }
  for (const mapPath of [...appMapCandidates].filter(p => scopedSet.has(p)).sort()) {
    const raw = getFull(mapPath);
    if (typeof raw !== 'string') continue;
    try {
      JSON.parse(raw);
    } catch {
      rawFindings.push({
        filePath: mapPath,
        line: 1,
        order: 0,
        code: 'invalid-json',
        category: 'json syntax',
        defaultSeverity: 'error',
        detail: formatTeachingDetail({
          invariant: `${mapPath} contains invalid JSON`,
          fix: `Repair the JSON syntax in ${mapPath}`,
          rerun: 'pdd lint',
        }),
      });
    }
  }

  // Coded `.ui.svg` structural findings inside unified offline core (no duplicate missing-link errors).
  const svgStats = { drawings: 0 };
  if (includeSvg && targetPrompts.length > 0) {
    const sharedReadCache = new Map([...promptCache, ...fullCache]);
    rawFindings.push(
      ...collectSvgLayoutFindings({
        root: realRoot,
        files: allowedFiles,
        promptPaths: targetPrompts,
        readCache: sharedReadCache,
        statsOut: svgStats,
      }),
    );
  }

  const promptFilterSet = isReportingScoped ? targetPromptSet : null;
  const deletedPrompts = hasExplicitScope
    ? [...(scope.deletedOrRenamedOldPaths ?? [])].filter(p => p.endsWith('.prompt.md'))
    : [];
  const productPromptMatchSet = deletedPrompts.length
    ? new Set([...targetPromptSet, ...deletedPrompts])
    : targetPromptSet;
  const runProductAudit = hasExplicitScope
    ? (scope.productPlan || targetPrompts.length > 0 || deletedPrompts.length > 0)
    : (tests === undefined);
  if (runProductAudit && scopedSet.has('product/plan.md')) {
    const planText = readSafeUtf8(realRoot, 'product/plan.md');
    if (typeof planText === 'string' && planText.trim()) {
      const mapText = scopedSet.has('product/map.md') ? (readSafeUtf8(realRoot, 'product/map.md') ?? '') : '';
      const mentionsExamples = /\bexamples\b/i.test(mapText) || /\bexamples\b/i.test(planText);
      const promptFiles = allPrompts.filter(p => mentionsExamples || !EXAMPLE_DIR.test(p)).map(p => ({ path: p, content: getPrompt(p) })).filter(r => typeof r.content === 'string');
      const filterProductByPrompt = hasExplicitScope ? !scope.productPlan : Boolean(promptFilterSet);
      for (const item of auditProductPlan({ mapText, planText, promptFiles }).findings) {
        if (!filterProductByPrompt || (Array.isArray(item.relatedPrompts) && item.relatedPrompts.some(p => productPromptMatchSet.has(p)))) {
          rawFindings.push({ ...item, defaultSeverity: 'warn' });
        }
      }
    }
  }

  rawFindings.sort((a, b) => a.filePath.localeCompare(b.filePath) || a.line - b.line || (a.order ?? 0) - (b.order ?? 0) || a.code.localeCompare(b.code));
  const warnings = [], errors = [], findings = [], seen = new Set();
  for (const item of rawFindings) {
    if (!NON_SUPPRESSIBLE_CONFIG_CODES.has(item.code) && effectiveDisabled.has(item.code)) continue;
    const severity = NON_SUPPRESSIBLE_CONFIG_CODES.has(item.code)
      ? (item.defaultSeverity ?? 'error')
      : (effectiveSeverities.get(item.code) ?? item.defaultSeverity ?? 'warn');
    if (severity === 'off') continue;
    const formatted = formatDiagnosticLine(item, severity);
    if (seen.has(formatted)) continue;
    seen.add(formatted);
    findings.push({ path: item.filePath, line: item.line, code: item.code, category: item.category, severity, message: item.detail, formatted });
    if (severity === 'error') errors.push(formatted); else warnings.push(formatted);
  }
  const testCount = targetScenarios.filter(sc => isCandidateScenarioJson(sc) && looksLikePddScenarioText(getFull(sc))).length;
  const counts = {
    prompts: targetPrompts.length,
    stories: targetStories.length,
    tests: testCount,
    drawings: svgStats.drawings,
    scenarios: testCount,
  };
  return {
    ok: errors.length === 0,
    configured: lintConfig.configured,
    warnings,
    errors,
    findings,
    notes: [...(lintConfig.notes ?? [])],
    effectiveDisabled,
    effectiveSeverities,
    untrustedConfigOverrides,
    counts,
  };
}
