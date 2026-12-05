// Prompt: prompts/cli/repo-hygiene-lint.prompt.md

// Project lint configuration loader (`pdd.json` "lint": `rules`, `scenario`, and `disable` read-compat).
import { spawnSync } from 'node:child_process';
import { lstatSync, realpathSync } from 'node:fs';
import { join } from 'node:path';
import { readSafeUtf8, resolveDefaultBaseRef } from './diagnostics.mjs';

const RULE_ID_RE = /^[A-Za-z0-9][A-Za-z0-9_.-]{0,63}$/;
const VALID_SEVERITIES = new Set(['off', 'warn', 'error']);
const REMOVED_LEGACY_KEYS = new Set(['commands', 'mutation_command', 'custom_rules']);

function mergeLintConfigSection(rawLint, { sourcePath, disabledRules, ruleSeverities, scenarioConfigRef, configErrors, notes }) {
  const addConfigError = detail => configErrors.push({
    filePath: sourcePath,
    line: 1,
    order: 0,
    code: 'lint-config-invalid',
    category: 'lint config',
    detail,
    fix: `Fix the invalid "lint" configuration entry in ${sourcePath}`,
  });

  if (typeof rawLint !== 'object' || rawLint === null || Array.isArray(rawLint)) {
    addConfigError(`"lint" in ${sourcePath} must be a JSON object.`);
    return;
  }

  for (const key of Object.keys(rawLint)) {
    if (REMOVED_LEGACY_KEYS.has(key) && rawLint[key] !== undefined && notes) {
      notes.push(`Note: ${sourcePath}: "lint.${key}" is ignored by pdd lint.`);
    }
  }

  // 7-line `lint.disable` read-compat so existing repos keep working smoothly.
  if (rawLint.disable !== undefined) {
    if (!Array.isArray(rawLint.disable) || rawLint.disable.some(id => typeof id !== 'string' || !RULE_ID_RE.test(id))) {
      addConfigError(`"lint.disable" in ${sourcePath} must be an array of valid rule IDs.`);
    } else {
      for (const id of rawLint.disable) disabledRules.add(id);
    }
  }

  if (rawLint.rules !== undefined) {
    if (!rawLint.rules || typeof rawLint.rules !== 'object' || Array.isArray(rawLint.rules)) {
      addConfigError(`"lint.rules" in ${sourcePath} must be an object mapping rule IDs to "off", "warn", or "error".`);
    } else {
      for (const [id, spec] of Object.entries(rawLint.rules)) {
        if (!RULE_ID_RE.test(id)) { addConfigError(`Invalid rule ID "${id}" in "lint.rules".`); continue; }
        const sev = typeof spec === 'string' ? spec : (spec && typeof spec === 'object' && !Array.isArray(spec) ? spec.severity : null);
        if (!VALID_SEVERITIES.has(sev)) { addConfigError(`Rule "${id}" in "lint.rules" must use severity "off", "warn", or "error".`); continue; }
        ruleSeverities.set(id, sev);
        if (sev === 'off') disabledRules.add(id);
        else disabledRules.delete(id);
      }
    }
  }

  if (rawLint.scenario !== undefined) {
    if (!rawLint.scenario || typeof rawLint.scenario !== 'object' || Array.isArray(rawLint.scenario)) {
      addConfigError(`"lint.scenario" in ${sourcePath} must be a JSON object with optional positive integers "max_steps" and "max_world_bytes".`);
    } else {
      for (const [k, v] of Object.entries(rawLint.scenario)) {
        if (k !== 'max_steps' && k !== 'max_world_bytes') {
          addConfigError(`Unknown key "${k}" in "lint.scenario" (${sourcePath}); allowed keys are "max_steps" and "max_world_bytes".`);
          continue;
        }
        if (!Number.isSafeInteger(v) || v < 1 || v > 1_000_000_000) {
          addConfigError(`"lint.scenario.${k}" in ${sourcePath} must be a positive integer.`);
          continue;
        }
        if (scenarioConfigRef) {
          if (k === 'max_steps') scenarioConfigRef.maxSteps = v;
          if (k === 'max_world_bytes') scenarioConfigRef.maxWorldBytes = v;
        }
      }
    }
  }
}

export function loadProjectLintConfig(rootOrObject) {
  const empty = {
    configured: false,
    disabledRules: new Set(),
    ruleSeverities: new Map(),
    scenarioConfig: { maxSteps: null, maxWorldBytes: null },
    configErrors: [],
    jsonErrors: [],
    notes: [],
  };
  if (!rootOrObject) return empty;
  const target = {
    disabledRules: new Set(),
    ruleSeverities: new Map(),
    scenarioConfigRef: { maxSteps: null, maxWorldBytes: null },
    configErrors: [],
    jsonErrors: [],
    notes: [],
  };
  const finalize = configured => ({
    configured,
    disabledRules: target.disabledRules,
    ruleSeverities: target.ruleSeverities,
    scenarioConfig: { ...target.scenarioConfigRef },
    configErrors: target.configErrors,
    jsonErrors: target.jsonErrors,
    notes: target.notes,
  });

  if (typeof rootOrObject === 'string') {
    let realRoot;
    try { realRoot = realpathSync(rootOrObject); } catch { return empty; }
    try {
      const st = lstatSync(join(realRoot, 'pdd.json'));
      if (st.isSymbolicLink()) {
        target.configErrors.push({
          filePath: 'pdd.json',
          line: 1,
          order: 0,
          code: 'lint-config-invalid',
          category: 'lint config',
          detail: 'pdd.json must be a regular file, not a symlink.',
          fix: 'Replace the symlink pdd.json with a regular file inside the repository',
        });
        return finalize(true);
      }
    } catch {
      return empty;
    }
    const rawText = readSafeUtf8(realRoot, 'pdd.json');
    if (rawText === null) return empty;
    let parsed;
    try {
      parsed = JSON.parse(rawText);
    } catch {
      target.jsonErrors.push({
        filePath: 'pdd.json',
        line: 1,
        order: 0,
        code: 'invalid-json',
        category: 'json syntax',
        detail: 'pdd.json contains invalid JSON.',
        fix: 'Repair the JSON syntax in pdd.json',
      });
      return finalize(true);
    }
    if (parsed && typeof parsed === 'object' && !Array.isArray(parsed) && Object.hasOwn(parsed, 'lint') && parsed.lint !== undefined && parsed.lint !== null) {
      mergeLintConfigSection(parsed.lint, { sourcePath: 'pdd.json', ...target });
      return finalize(true);
    }
    return empty;
  }

  if (typeof rootOrObject === 'object' && !Array.isArray(rootOrObject)) {
    const rawLint = Object.hasOwn(rootOrObject, 'lint') ? rootOrObject.lint : rootOrObject;
    if (rawLint === undefined || rawLint === null) return empty;
    mergeLintConfigSection(rawLint, { sourcePath: 'pdd.json', ...target });
    return finalize(true);
  }
  return empty;
}

export function loadBaseTrustedLintOverrides(root, { baseRef } = {}) {
  const empty = {
    baseAvailable: false,
    baseSha: null,
    disabledRules: new Set(),
    ruleSeverities: new Map(),
    scenarioConfig: { maxSteps: null, maxWorldBytes: null },
  };
  if (!root || typeof root !== 'string') return empty;
  let realRoot;
  try { realRoot = realpathSync(root); } catch { return empty; }
  const ref = baseRef || resolveDefaultBaseRef(realRoot);
  if (!ref) return empty;
  const resolved = spawnSync('git', ['rev-parse', '--verify', `${ref}^{commit}`], { cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] });
  const commit = resolved.status === 0 && resolved.stdout.trim() ? resolved.stdout.trim() : null;
  if (!commit) return empty;
  const mb = spawnSync('git', ['merge-base', 'HEAD', commit], { cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] });
  if (mb.status !== 0 || !mb.stdout.trim()) return empty;
  const baseSha = mb.stdout.trim();

  const target = {
    disabledRules: new Set(),
    ruleSeverities: new Map(),
    scenarioConfigRef: { maxSteps: null, maxWorldBytes: null },
    configErrors: [],
    notes: [],
  };
  const showPkg = spawnSync('git', ['show', `${baseSha}:pdd.json`], {
    cwd: realRoot, encoding: 'utf8', maxBuffer: 2 * 1024 * 1024, stdio: ['ignore', 'pipe', 'ignore'],
  });
  if (showPkg.status === 0 && typeof showPkg.stdout === 'string') {
    try {
      const parsed = JSON.parse(showPkg.stdout);
      if (parsed && typeof parsed === 'object' && !Array.isArray(parsed) && parsed.lint && typeof parsed.lint === 'object' && !Array.isArray(parsed.lint)) {
        mergeLintConfigSection(parsed.lint, { sourcePath: `${baseSha}:pdd.json`, ...target });
      }
    } catch {}
  }

  return {
    baseAvailable: true,
    baseSha,
    disabledRules: target.disabledRules,
    ruleSeverities: target.ruleSeverities,
    scenarioConfig: { ...target.scenarioConfigRef },
  };
}
