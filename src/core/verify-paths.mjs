// Prompt: prompts/cli/prove.prompt.md

// Universal G2 Feature Map (`verify.test`, `verify.paths[]`) schema parser, glob matcher, and open capability prober.
import { spawnSync } from 'node:child_process';
import { existsSync, lstatSync, readdirSync, realpathSync } from 'node:fs';
import { homedir } from 'node:os';
import { join } from 'node:path';
import { isTestOwnedPath } from '../file-owner.mjs';
import { isConfiguredTestPath, isNonProductionPyprojectEdit, readPytestTestpaths } from '../shared/test-paths.mjs';
import { canonicalRepoPath, formatTeachingDetail, readSafeUtf8 } from './lint/diagnostics.mjs';
import { compileGlobMatcher } from '../shared/glob-match.mjs';
import { SHARED_SURFACE_COLS, clean, csv, findSectionLines, isSeparatorRow, tableCells } from './product/markdown-utils.mjs';

const MAX_VERIFY_PATHS = 100;
const MAX_VERIFY_HOOKS = 25;
const MAX_EVIDENCE_SUITES = 20;
const PROOF_TIERS = new Set(['simulated', 'real-host', 'adversarial']);
const EVIDENCE_JUDGES = new Set(['expect', 'same', 'flip', 'upgrade']);
const EVIDENCE_CONTROL_MUST = new Set(['red', 'same']);
const EXTERNAL_KINDS = new Set(['cli', 'web', 'playwright', 'command']);
const PERF_METRIC_RE = /^(?:duration_ms|json:[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*)$/;
const FORBIDDEN_METRIC_SEGS = new Set(['__proto__', 'constructor', 'prototype']);
const PATH_ID_RE = /^[A-Za-z0-9][A-Za-z0-9_.:-]{0,63}$/;
const CAPABILITY_RE = /^[A-Za-z0-9][A-Za-z0-9_.:-]{0,63}$/;
const NON_SURFACE_PATH_RE = /^(?:docs|prompts|user_stories|pdd\/stories|contracts)\/|\.prompt\.md$|\.mdx?$|^(?:README|CHANGELOG|LICENSE|AGENTS|CLAUDE)(?:\.[^/]+)?$|^(?:\.github\/)?CODEOWNERS$|^(?:pdd|pdd-workspace|pdd-bindings)\.json$|(?:^|\/)(?:__pycache__|\.pytest_cache|node_modules|\.venv|venv)\/|\.(?:pyc|pyo)$|(?:^|\/)(?:\.DS_Store|\.gitignore)$/i;

const isSafeEvidenceRelPath = p => typeof p === 'string' && (p.trim() === '.' || canonicalRepoPath(p.trim()));

function parseEvidenceSuite(item, idx, { sourcePath, seenIds, isSingle }) {
  const errors = [];
  const prefix = isSingle ? `${sourcePath}: verify.evidence` : `${sourcePath}: verify.evidence[${idx}]`;
  if (!item || typeof item !== 'object' || Array.isArray(item)) {
    return { suite: null, errors: [`${prefix} must be an object.`] };
  }
  const rawId = item.id === undefined && isSingle ? 'evidence' : (typeof item.id === 'string' ? item.id.trim() : '');
  if (!PATH_ID_RE.test(rawId)) {
    errors.push(`${prefix}.id must be a valid identifier.`);
  } else if (seenIds.has(rawId)) {
    errors.push(`${sourcePath}: duplicate verify.evidence id "${rawId}".`);
  } else {
    seenIds.add(rawId);
  }
  const name = typeof item.name === 'string' && item.name.trim() ? item.name.trim() : (rawId || 'evidence');
  let tier = 'real-host';
  if (item.tier !== undefined) {
    const normTier = typeof item.tier === 'string' ? item.tier.trim().toLowerCase() : '';
    if (!PROOF_TIERS.has(normTier)) errors.push(`${prefix}.tier must be one of "simulated", "real-host", or "adversarial".`);
    else tier = normTier;
  }
  let when = null;
  let matchers = null;
  if (item.when !== undefined) {
    const rawWhen = typeof item.when === 'string' ? [item.when] : item.when;
    if (!Array.isArray(rawWhen) || !rawWhen.length || rawWhen.some(g => typeof g !== 'string')) {
      errors.push(`${prefix}.when must be a non-empty glob or array of globs.`);
    } else {
      const compiled = rawWhen.map(compileGlobMatcher);
      if (compiled.some(m => m === null)) errors.push(`${prefix}.when contains an invalid or oversized glob.`);
      else { when = rawWhen; matchers = compiled; }
    }
  }
  let needs = [];
  if (item.needs !== undefined) {
    const rawNeeds = typeof item.needs === 'string' ? [item.needs] : item.needs;
    if (!Array.isArray(rawNeeds) || rawNeeds.some(c => typeof c !== 'string' || !CAPABILITY_RE.test(c.trim()))) {
      errors.push(`${prefix}.needs must be an array of capability identifiers.`);
    } else {
      needs = [...new Set(rawNeeds.map(c => c.trim()))];
    }
  }
  let cand = null;
  if (item.cand !== undefined) {
    if (typeof item.cand !== 'string' || !item.cand.trim()) errors.push(`${prefix}.cand must be a nonblank string.`);
    else cand = item.cand.trim();
  }
  let base = null;
  if (item.base !== undefined) {
    if (typeof item.base !== 'string' || !item.base.trim()) errors.push(`${prefix}.base must be a nonblank string.`);
    else base = item.base.trim();
  }
  let env = null;
  if (item.env !== undefined) {
    if (!item.env || typeof item.env !== 'object' || Array.isArray(item.env)
      || Object.values(item.env).some(v => v !== null && typeof v !== 'string')) {
      errors.push(`${prefix}.env must be an object mapping variable names to strings or null.`);
    } else {
      env = { ...item.env };
    }
  }
  const targets = [];
  if (!Array.isArray(item.targets) || item.targets.length === 0) {
    errors.push(`${prefix}.targets must be a non-empty array of target objects.`);
  } else {
    const tIds = new Set();
    for (let i = 0; i < item.targets.length; i++) {
      const t = item.targets[i];
      if (!t || typeof t !== 'object' || Array.isArray(t)) { errors.push(`${prefix}.targets[${i}] must be an object.`); continue; }
      const tid = typeof t.id === 'string' ? t.id.trim() : '';
      if (!PATH_ID_RE.test(tid)) { errors.push(`${prefix}.targets[${i}].id must be a valid identifier.`); continue; }
      if (tIds.has(tid)) { errors.push(`${prefix}: duplicate target id "${tid}".`); continue; }
      tIds.add(tid);
      if (!isSafeEvidenceRelPath(t.from)) { errors.push(`${prefix}.targets["${tid}"].from must be a safe repository-relative path.`); continue; }
      if (t.home !== undefined && !isSafeEvidenceRelPath(t.home)) { errors.push(`${prefix}.targets["${tid}"].home must be a safe repository-relative path.`); continue; }
      targets.push({
        id: tid,
        from: t.from.trim(),
        ...(t.home !== undefined ? { home: t.home.trim() } : {}),
        ...(typeof t.ref === 'string' && t.ref.trim() ? { ref: t.ref.trim() } : {}),
        ...(t.gitInit === true ? { gitInit: true } : {}),
      });
    }
  }
  const probes = [];
  if (!Array.isArray(item.probes) || item.probes.length === 0) {
    errors.push(`${prefix}.probes must be a non-empty array of probe objects.`);
  } else {
    const pIds = new Set();
    for (let i = 0; i < item.probes.length; i++) {
      const p = item.probes[i];
      if (!p || typeof p !== 'object' || Array.isArray(p)) { errors.push(`${prefix}.probes[${i}] must be an object.`); continue; }
      const pid = typeof p.id === 'string' ? p.id.trim() : '';
      if (!PATH_ID_RE.test(pid)) { errors.push(`${prefix}.probes[${i}].id must be a valid identifier.`); continue; }
      if (pIds.has(pid)) { errors.push(`${prefix}: duplicate probe id "${pid}".`); continue; }
      pIds.add(pid);
      if (!Array.isArray(p.run) || p.run.length === 0 || p.run.some(tok => typeof tok !== 'string' || !tok.length)) {
        errors.push(`${prefix}.probes["${pid}"].run must be a non-empty array of strings.`);
        continue;
      }
      const judge = typeof p.judge === 'string' ? p.judge.trim() : '';
      if (!EVIDENCE_JUDGES.has(judge)) {
        errors.push(`${prefix}.probes["${pid}"].judge must be one of "expect", "same", "flip", or "upgrade".`);
        continue;
      }
      const probe = { id: pid, run: [...p.run], judge };
      if (p.on !== undefined) probe.on = Array.isArray(p.on) ? p.on.map(String) : [String(p.on)];
      if (p.expect && typeof p.expect === 'object' && !Array.isArray(p.expect)) probe.expect = { ...p.expect };
      if (typeof p.symptom === 'string') probe.symptom = p.symptom;
      if (Array.isArray(p.seed) && p.seed.every(tok => typeof tok === 'string')) probe.seed = [...p.seed];
      if (Array.isArray(p.handoff) && p.handoff.every(tok => typeof tok === 'string')) probe.handoff = [...p.handoff];
      if (p.env && typeof p.env === 'object' && !Array.isArray(p.env)) probe.env = { ...p.env };
      if (Number.isInteger(p.timeout) && p.timeout > 0) probe.timeout = p.timeout;
      probes.push(probe);
    }
  }
  const controls = [];
  if (item.controls !== undefined) {
    if (!Array.isArray(item.controls)) {
      errors.push(`${prefix}.controls must be an array of control objects.`);
    } else {
      for (let i = 0; i < item.controls.length; i++) {
        const c = item.controls[i];
        if (!c || typeof c !== 'object' || Array.isArray(c)) { errors.push(`${prefix}.controls[${i}] must be an object.`); continue; }
        const cid = typeof c.id === 'string' ? c.id.trim() : '';
        if (!PATH_ID_RE.test(cid)) { errors.push(`${prefix}.controls[${i}].id must be a valid identifier.`); continue; }
        if (typeof c.patch !== 'string' || !canonicalRepoPath(c.patch.trim())) {
          errors.push(`${prefix}.controls["${cid}"].patch must be a safe repository-relative file path.`);
          continue;
        }
        const probeId = typeof c.probe === 'string' ? c.probe.trim() : '';
        if (!PATH_ID_RE.test(probeId)) { errors.push(`${prefix}.controls["${cid}"].probe must name a valid probe id.`); continue; }
        const must = typeof c.must === 'string' ? c.must.trim() : '';
        if (!EVIDENCE_CONTROL_MUST.has(must)) {
          errors.push(`${prefix}.controls["${cid}"].must must be "red" or "same".`);
          continue;
        }
        controls.push({
          id: cid,
          patch: c.patch.trim(),
          probe: probeId,
          ...(typeof c.on === 'string' && c.on.trim() ? { on: c.on.trim() } : {}),
          must,
        });
      }
    }
  }
  const masks = Array.isArray(item.masks) ? item.masks.filter(m => m && typeof m === 'object' && !Array.isArray(m)).map(m => ({ ...m })) : [];
  const requireRedControl = typeof item.requireRedControl === 'boolean' ? item.requireRedControl : undefined;
  if (errors.length > 0) return { suite: null, errors };
  return {
    suite: {
      id: rawId,
      name,
      tier,
      ...(when ? { when, matchers } : {}),
      needs,
      ...(cand ? { cand } : {}),
      ...(base ? { base } : {}),
      ...(env ? { env } : {}),
      targets,
      probes,
      controls,
      masks,
      ...(requireRedControl !== undefined ? { requireRedControl } : {}),
    },
    errors: [],
  };
}

export const isProductionSurfaceFile = filePath =>
  canonicalRepoPath(filePath) && !isTestOwnedPath(filePath) && !NON_SURFACE_PATH_RE.test(filePath);

export function parseVerifyConfig(raw, { sourcePath = 'pdd.json' } = {}) {
  const empty = { configured: false, source: sourcePath, test: null, report: null, formalCommand: null, mutationCommand: null, requiredTiers: [], evidence: [], paths: [], external: [], perf: [], errors: [] };
  if (raw === undefined || raw === null) return empty;
  const section = raw && typeof raw === 'object' && !Array.isArray(raw) && Object.hasOwn(raw, 'verify') ? raw.verify : raw;
  if (section === undefined || section === null) return empty;
  if (typeof section !== 'object' || Array.isArray(section)) {
    return { ...empty, configured: true, errors: [`${sourcePath}: "verify" must be a JSON object.`] };
  }

  const errors = [];
  let test = null;
  if (section.test !== undefined) {
    if (typeof section.test !== 'string' || !section.test.trim()) errors.push(`${sourcePath}: "verify.test" must be a nonblank command string.`);
    else test = section.test.trim();
  }
  let report = null;
  if (section.report !== undefined) {
    if (typeof section.report !== 'string' || !canonicalRepoPath(section.report.trim())) errors.push(`${sourcePath}: "verify.report" must be a repository-relative file path.`);
    else report = section.report.trim();
  }
  let formalCommand = null;
  if (section.formal_command !== undefined) {
    if (typeof section.formal_command !== 'string' || !section.formal_command.trim()) errors.push(`${sourcePath}: "verify.formal_command" must be a nonblank command string.`);
    else formalCommand = section.formal_command.trim();
  }
  let mutationCommand = null;
  if (section.mutation_command !== undefined) {
    if (typeof section.mutation_command !== 'string' || !section.mutation_command.trim()) errors.push(`${sourcePath}: "verify.mutation_command" must be a nonblank command string.`);
    else mutationCommand = section.mutation_command.trim();
  }
  const requiredTiers = [];
  if (section.required_tiers !== undefined) {
    const rawTiers = typeof section.required_tiers === 'string' ? [section.required_tiers] : section.required_tiers;
    if (!Array.isArray(rawTiers)) {
      errors.push(`${sourcePath}: "verify.required_tiers" must be an array of proof tier names ("simulated", "real-host", "adversarial").`);
    } else {
      const seenTiers = new Set();
      for (const entry of rawTiers) {
        const norm = typeof entry === 'string' ? entry.trim().toLowerCase() : '';
        if (!PROOF_TIERS.has(norm)) {
          errors.push(`${sourcePath}: "verify.required_tiers" entry "${String(entry)}" must be one of "simulated", "real-host", or "adversarial".`);
        } else if (!seenTiers.has(norm)) {
          seenTiers.add(norm);
          requiredTiers.push(norm);
        }
      }
    }
  }
  const evidence = [];
  if (section.evidence !== undefined) {
    const isSingle = Boolean(section.evidence && typeof section.evidence === 'object' && !Array.isArray(section.evidence));
    const rawSuites = isSingle ? [section.evidence] : section.evidence;
    if (!Array.isArray(rawSuites)) {
      errors.push(`${sourcePath}: "verify.evidence" must be an evidence suite object or array of suite objects.`);
    } else if (rawSuites.length > MAX_EVIDENCE_SUITES) {
      errors.push(`${sourcePath}: "verify.evidence" exceeds the maximum of ${MAX_EVIDENCE_SUITES} suites.`);
    } else {
      const seenEvIds = new Set();
      for (let i = 0; i < rawSuites.length; i++) {
        const parsed = parseEvidenceSuite(rawSuites[i], i, { sourcePath, seenIds: seenEvIds, isSingle });
        errors.push(...parsed.errors);
        if (parsed.suite) evidence.push(parsed.suite);
      }
    }
  }

  const paths = [];
  const seenIds = new Set();
  if (section.paths !== undefined) {
    if (!Array.isArray(section.paths)) errors.push(`${sourcePath}: "verify.paths" must be an array of path recipe objects.`);
    else if (section.paths.length > MAX_VERIFY_PATHS) errors.push(`${sourcePath}: "verify.paths" exceeds the maximum of ${MAX_VERIFY_PATHS} entries.`);
    else {
      for (let i = 0; i < section.paths.length; i++) {
        const item = section.paths[i];
        if (!item || typeof item !== 'object' || Array.isArray(item)) { errors.push(`${sourcePath}: verify.paths[${i}] must be an object.`); continue; }
        const id = typeof item.id === 'string' ? item.id.trim() : '';
        if (!PATH_ID_RE.test(id)) { errors.push(`${sourcePath}: verify.paths[${i}].id must be a valid identifier.`); continue; }
        if (seenIds.has(id)) { errors.push(`${sourcePath}: duplicate verify.paths id "${id}".`); continue; }
        seenIds.add(id);

        const name = typeof item.name === 'string' && item.name.trim() ? item.name.trim() : id;
        const rawWhen = typeof item.when === 'string' ? [item.when] : item.when;
        if (!Array.isArray(rawWhen) || !rawWhen.length || rawWhen.some(g => typeof g !== 'string')) {
          errors.push(`${sourcePath}: verify.paths["${id}"].when must be a non-empty glob or array of globs.`);
          continue;
        }
        const matchers = rawWhen.map(compileGlobMatcher);
        if (matchers.some(m => m === null)) { errors.push(`${sourcePath}: verify.paths["${id}"].when contains an invalid or oversized glob.`); continue; }
        const run = typeof item.run === 'string' ? item.run.trim() : '';
        if (!run) { errors.push(`${sourcePath}: verify.paths["${id}"].run must be a nonblank command string.`); continue; }

        let scope = null;
        if (item.scope !== undefined) {
          if (typeof item.scope !== 'string' || !PATH_ID_RE.test(item.scope.trim())) {
            errors.push(`${sourcePath}: verify.paths["${id}"].scope must be a valid identifier.`);
            continue;
          }
          scope = item.scope.trim().toLowerCase();
        }
        let tier = null;
        if (item.tier !== undefined) {
          const normTier = typeof item.tier === 'string' ? item.tier.trim().toLowerCase() : '';
          if (!PROOF_TIERS.has(normTier)) {
            errors.push(`${sourcePath}: verify.paths["${id}"].tier must be one of "simulated", "real-host", or "adversarial".`);
            continue;
          }
          tier = normTier;
        }
        let needs = [];
        if (item.needs !== undefined) {
          const rawNeeds = typeof item.needs === 'string' ? [item.needs] : item.needs;
          if (!Array.isArray(rawNeeds) || rawNeeds.some(c => typeof c !== 'string' || !CAPABILITY_RE.test(c.trim()))) {
            errors.push(`${sourcePath}: verify.paths["${id}"].needs must be an array of capability identifiers.`);
            continue;
          }
          needs = [...new Set(rawNeeds.map(c => c.trim()))];
        }
        paths.push({ id, name, ...(scope ? { scope } : {}), ...(tier ? { tier } : {}), when: rawWhen, matchers, run, needs });
      }
    }
  }
  const parseHookEntries = (rawList, keyName, extraParse) => {
    const out = [], seen = new Set();
    if (rawList === undefined) return out;
    if (!Array.isArray(rawList)) { errors.push(`${sourcePath}: "verify.${keyName}" must be an array.`); return out; }
    if (rawList.length > MAX_VERIFY_HOOKS) { errors.push(`${sourcePath}: "verify.${keyName}" exceeds the maximum of ${MAX_VERIFY_HOOKS} entries.`); return out; }
    for (let i = 0; i < rawList.length; i++) {
      const item = Object.hasOwn(rawList, i) ? rawList[i] : undefined;
      if (!item || typeof item !== 'object' || Array.isArray(item)) { errors.push(`${sourcePath}: verify.${keyName}[${i}] must be an object.`); continue; }
      const id = Object.hasOwn(item, 'id') && typeof item.id === 'string' ? item.id.trim() : '';
      if (!PATH_ID_RE.test(id)) { errors.push(`${sourcePath}: verify.${keyName}[${i}].id must be a valid identifier.`); continue; }
      if (seen.has(id)) { errors.push(`${sourcePath}: duplicate verify.${keyName} id "${id}".`); continue; }
      seen.add(id);
      const name = Object.hasOwn(item, 'name') && typeof item.name === 'string' && item.name.trim() ? item.name.trim() : id;
      const run = Object.hasOwn(item, 'run') && typeof item.run === 'string' ? item.run.trim() : '';
      if (!run) { errors.push(`${sourcePath}: verify.${keyName}["${id}"].run must be a nonblank command string.`); continue; }
      let when = [], matchers = [];
      if (Object.hasOwn(item, 'when') && item.when !== undefined) {
        const rawWhen = typeof item.when === 'string' ? [item.when] : item.when;
        if (!Array.isArray(rawWhen) || !rawWhen.length) {
          errors.push(`${sourcePath}: verify.${keyName}["${id}"].when must be a non-empty glob or array of globs.`);
          continue;
        }
        const denseWhen = [];
        let badWhen = false;
        for (let j = 0; j < rawWhen.length; j += 1) {
          const g = Object.hasOwn(rawWhen, j) ? rawWhen[j] : undefined;
          if (typeof g !== 'string') { badWhen = true; break; }
          denseWhen.push(g);
        }
        if (badWhen) {
          errors.push(`${sourcePath}: verify.${keyName}["${id}"].when must be a non-empty glob or array of globs.`);
          continue;
        }
        matchers = denseWhen.map(compileGlobMatcher);
        if (matchers.some(m => m === null)) { errors.push(`${sourcePath}: verify.${keyName}["${id}"].when contains an invalid or oversized glob.`); continue; }
        when = denseWhen;
      }
      let needs = [];
      if (Object.hasOwn(item, 'needs') && item.needs !== undefined) {
        const rawNeeds = typeof item.needs === 'string' ? [item.needs] : item.needs;
        if (!Array.isArray(rawNeeds)) {
          errors.push(`${sourcePath}: verify.${keyName}["${id}"].needs must be an array of capability identifiers.`);
          continue;
        }
        const denseNeeds = [];
        let badNeed = false;
        for (let j = 0; j < rawNeeds.length; j += 1) {
          const c = Object.hasOwn(rawNeeds, j) ? rawNeeds[j] : undefined;
          if (typeof c !== 'string' || !CAPABILITY_RE.test(c.trim())) { badNeed = true; break; }
          denseNeeds.push(c.trim());
        }
        if (badNeed) {
          errors.push(`${sourcePath}: verify.${keyName}["${id}"].needs must be an array of capability identifiers.`);
          continue;
        }
        needs = [...new Set(denseNeeds)];
      }
      let timeoutMs = null;
      if (Object.hasOwn(item, 'timeout_ms') && item.timeout_ms !== undefined) {
        if (!Number.isInteger(item.timeout_ms) || item.timeout_ms < 100 || item.timeout_ms > 1_800_000) {
          errors.push(`${sourcePath}: verify.${keyName}["${id}"].timeout_ms must be an integer in 100..1800000.`);
          continue;
        }
        timeoutMs = item.timeout_ms;
      }
      const extra = extraParse(item, id);
      if (extra === null) continue;
      out.push({ id, name, when, matchers, run, needs, timeoutMs, ...extra });
    }
    return out;
  };

  const external = parseHookEntries(Object.hasOwn(section, 'external') ? section.external : undefined, 'external', (item, id) => {
    let kind = 'command';
    if (Object.hasOwn(item, 'kind') && item.kind !== undefined) {
      const k = typeof item.kind === 'string' ? item.kind.trim().toLowerCase() : '';
      if (!EXTERNAL_KINDS.has(k)) { errors.push(`${sourcePath}: verify.external["${id}"].kind must be one of "cli", "web", "playwright", or "command".`); return null; }
      kind = k;
    }
    return { kind };
  });

  const perf = parseHookEntries(Object.hasOwn(section, 'perf') ? section.perf : undefined, 'perf', (item, id) => {
    const rawMetric = Object.hasOwn(item, 'metric') && item.metric !== undefined ? item.metric : 'duration_ms';
    if (typeof rawMetric !== 'string' || !PERF_METRIC_RE.test(rawMetric.trim()) || rawMetric.trim().split(/[:.]/).some(seg => FORBIDDEN_METRIC_SEGS.has(seg))) {
      errors.push(`${sourcePath}: verify.perf["${id}"].metric must be "duration_ms" or "json:<field>".`);
      return null;
    }
    const metric = rawMetric.trim();
    const rawMaxPct = Object.hasOwn(item, 'max_regression_pct') && item.max_regression_pct !== undefined ? item.max_regression_pct : 20;
    if (typeof rawMaxPct !== 'number' || !Number.isFinite(rawMaxPct) || rawMaxPct < 0 || rawMaxPct > 500) {
      errors.push(`${sourcePath}: verify.perf["${id}"].max_regression_pct must be a number in 0..500.`);
      return null;
    }
    let maxAbsoluteMs = null;
    if (Object.hasOwn(item, 'max_absolute_ms') && item.max_absolute_ms !== undefined) {
      if (typeof item.max_absolute_ms !== 'number' || !Number.isFinite(item.max_absolute_ms) || item.max_absolute_ms <= 0) {
        errors.push(`${sourcePath}: verify.perf["${id}"].max_absolute_ms must be a positive number.`);
        return null;
      }
      maxAbsoluteMs = item.max_absolute_ms;
    }
    const defaultMinDelta = metric === 'duration_ms' ? 50 : 0;
    const rawMinDelta = Object.hasOwn(item, 'min_delta_ms') && item.min_delta_ms !== undefined ? item.min_delta_ms : defaultMinDelta;
    if (typeof rawMinDelta !== 'number' || !Number.isFinite(rawMinDelta) || rawMinDelta < 0) {
      errors.push(`${sourcePath}: verify.perf["${id}"].min_delta_ms must be a non-negative number.`);
      return null;
    }
    const rawSamples = Object.hasOwn(item, 'samples') && item.samples !== undefined ? item.samples : 1;
    if (!Number.isInteger(rawSamples) || rawSamples < 1 || rawSamples > 10) {
      errors.push(`${sourcePath}: verify.perf["${id}"].samples must be an integer in 1..10.`);
      return null;
    }
    return { metric, maxRegressionPct: rawMaxPct, maxAbsoluteMs, minDeltaMs: rawMinDelta, samples: rawSamples };
  });

  return {
    configured: Boolean(test || report || formalCommand || mutationCommand || requiredTiers.length || evidence.length || paths.length || external.length || perf.length || errors.length),
    source: sourcePath,
    test,
    report,
    formalCommand,
    mutationCommand,
    requiredTiers,
    evidence,
    paths,
    external,
    perf,
    errors,
  };
}

export function loadVerifyConfig(rootOrObject, { gitRef } = {}) {
  if (!rootOrObject) return { ...parseVerifyConfig(null), loadStatus: 'unreadable' };
  if (typeof rootOrObject === 'object') {
    const parsed = parseVerifyConfig(rootOrObject, { sourcePath: 'pdd.json' });
    return { ...parsed, loadStatus: parsed.errors.length > 0 ? 'invalid' : (parsed.configured ? 'ok' : 'absent') };
  }
  let realRoot;
  try { realRoot = realpathSync(rootOrObject); } catch { return { ...parseVerifyConfig(null), loadStatus: 'unreadable' }; }

  let rawText = null;
  let sourcePath = 'pdd.json';
  if (gitRef) {
    // Distinguish genuinely absent pdd.json on a verified commit from an invalid/unavailable Git object.
    const commitCheck = spawnSync('git', ['cat-file', '-e', `${gitRef}^{commit}`], { cwd: realRoot, encoding: 'utf8', stdio: ['ignore', 'ignore', 'ignore'] });
    if (commitCheck.status !== 0) {
      return { ...parseVerifyConfig(null, { sourcePath: `${gitRef}:pdd.json` }), loadStatus: 'unreadable' };
    }
    const res = spawnSync('git', ['show', `${gitRef}:pdd.json`], { cwd: realRoot, encoding: 'utf8', maxBuffer: 2 * 1024 * 1024, stdio: ['ignore', 'pipe', 'pipe'] });
    if (res.status === 0 && typeof res.stdout === 'string') {
      rawText = res.stdout;
      sourcePath = `${gitRef}:pdd.json`;
    } else {
      const errMsg = String(res.stderr ?? '');
      const genuinelyAbsent = /does not exist in|exists on disk, but not in/i.test(errMsg);
      return {
        ...parseVerifyConfig(null, { sourcePath: `${gitRef}:pdd.json` }),
        loadStatus: genuinelyAbsent ? 'absent' : 'unreadable',
      };
    }
  } else {
    const pddPath = join(realRoot, 'pdd.json');
    if (!existsSync(pddPath)) return { ...parseVerifyConfig(null, { sourcePath: null }), loadStatus: 'absent' };
    rawText = readSafeUtf8(realRoot, 'pdd.json');
    if (rawText === null) return { ...parseVerifyConfig(null, { sourcePath: 'pdd.json' }), loadStatus: 'unreadable' };
  }
  if (rawText === null) return { ...parseVerifyConfig(null, { sourcePath: null }), loadStatus: 'absent' };
  try {
    const parsed = parseVerifyConfig(JSON.parse(rawText), { sourcePath });
    return { ...parsed, loadStatus: parsed.errors.length > 0 ? 'invalid' : (parsed.configured ? 'ok' : 'absent') };
  } catch {
    return { configured: true, source: sourcePath, test: null, report: null, formalCommand: null, mutationCommand: null, requiredTiers: [], evidence: [], paths: [], external: [], perf: [], errors: [`${sourcePath}: invalid JSON.`], loadStatus: 'invalid' };
  }
}

function matchHookList(recipes = [], touchedFiles = []) {
  const fileSet = new Set();
  if (Array.isArray(touchedFiles)) {
    for (let i = 0; i < touchedFiles.length; i += 1) {
      if (!Object.hasOwn(touchedFiles, i)) continue;
      const f = touchedFiles[i];
      if (typeof f === 'string' && f.trim()) fileSet.add(f.replace(/^\.\//, ''));
    }
  }
  const cleanFiles = [...fileSet].sort();
  const matched = [];
  if (!Array.isArray(recipes)) return matched;
  for (let i = 0; i < recipes.length; i += 1) {
    if (!Object.hasOwn(recipes, i)) continue;
    const recipe = recipes[i];
    if (!recipe || typeof recipe !== 'object') continue;
    if (!Array.isArray(recipe.matchers) || recipe.matchers.length === 0) {
      matched.push({ ...recipe, matchedFiles: [] });
      continue;
    }
    const matchedFiles = cleanFiles.filter(f => recipe.matchers.some(m => m.test(f)));
    if (matchedFiles.length > 0) matched.push({ ...recipe, matchedFiles });
  }
  return matched;
}

export function matchVerifyEvidence(verifyConfig, touchedFiles = []) {
  const list = verifyConfig && typeof verifyConfig === 'object' && Object.hasOwn(verifyConfig, 'evidence') ? verifyConfig.evidence : [];
  return matchHookList(list, touchedFiles);
}

export function matchExternalChecks(verifyConfig, touchedFiles = []) {
  const list = verifyConfig && typeof verifyConfig === 'object' && Object.hasOwn(verifyConfig, 'external') ? verifyConfig.external : [];
  return matchHookList(list, touchedFiles);
}

export function matchPerfChecks(verifyConfig, touchedFiles = []) {
  const list = verifyConfig && typeof verifyConfig === 'object' && Object.hasOwn(verifyConfig, 'perf') ? verifyConfig.perf : [];
  return matchHookList(list, touchedFiles);
}

export function extractPerfMetric(metric = 'duration_ms', rawOpts = {}) {
  const opts = rawOpts && typeof rawOpts === 'object' ? rawOpts : {};
  const durationMs = Object.hasOwn(opts, 'durationMs') ? opts.durationMs : undefined;
  const stdout = Object.hasOwn(opts, 'stdout') ? opts.stdout : '';
  if (metric === 'duration_ms') {
    if (typeof durationMs !== 'number' || !Number.isFinite(durationMs) || durationMs < 0) return { ok: false, value: null, reason: 'invalid durationMs' };
    return { ok: true, value: durationMs, reason: 'ok' };
  }
  if (typeof metric !== 'string' || !PERF_METRIC_RE.test(metric) || !metric.startsWith('json:')) {
    return { ok: false, value: null, reason: `invalid metric "${String(metric)}"` };
  }
  const segs = metric.slice(5).split('.');
  if (segs.length === 0 || segs.some(s => !s || FORBIDDEN_METRIC_SEGS.has(s))) return { ok: false, value: null, reason: `invalid metric field "${metric}"` };
  const lines = String(stdout ?? '').split(/\r?\n/).map(l => l.trim()).filter(Boolean).reverse();
  let lastObj = null;
  for (const line of lines) {
    if (!line.startsWith('{') || !line.endsWith('}')) continue;
    let parsed;
    try { parsed = JSON.parse(line); } catch { continue; }
    if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) { lastObj = parsed; break; }
  }
  if (!lastObj) return { ok: false, value: null, reason: `missing JSON object line for "${metric}" in stdout` };
  let cur = lastObj;
  for (const seg of segs) {
    if (cur !== null && typeof cur === 'object' && !Array.isArray(cur) && Object.hasOwn(cur, seg)) cur = cur[seg];
    else return { ok: false, value: null, reason: `missing field "${metric}" in last stdout JSON object` };
  }
  if (typeof cur === 'number' && Number.isFinite(cur) && cur >= 0) return { ok: true, value: cur, reason: 'ok' };
  return { ok: false, value: null, reason: `non-numeric or negative "${metric}" in last stdout JSON object` };
}

function medianOf(nums) {
  const sorted = [...nums].sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 1 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
}

export function evaluatePerfBudget(rawOpts = {}) {
  const opts = rawOpts && typeof rawOpts === 'object' ? rawOpts : {};
  const baseSamples = Object.hasOwn(opts, 'baseSamples') ? opts.baseSamples : undefined;
  const headSamples = Object.hasOwn(opts, 'headSamples') ? opts.headSamples : undefined;
  const maxRegressionPct = Object.hasOwn(opts, 'maxRegressionPct') && opts.maxRegressionPct !== undefined ? opts.maxRegressionPct : 20;
  const maxAbsoluteMs = Object.hasOwn(opts, 'maxAbsoluteMs') && opts.maxAbsoluteMs !== undefined ? opts.maxAbsoluteMs : null;
  const minDeltaMs = Object.hasOwn(opts, 'minDeltaMs') && opts.minDeltaMs !== undefined ? opts.minDeltaMs : 50;
  const metric = Object.hasOwn(opts, 'metric') && opts.metric !== undefined ? opts.metric : 'duration_ms';

  if (typeof maxRegressionPct !== 'number' || !Number.isFinite(maxRegressionPct) || maxRegressionPct < 0 || maxRegressionPct > 500
    || typeof minDeltaMs !== 'number' || !Number.isFinite(minDeltaMs) || minDeltaMs < 0
    || (maxAbsoluteMs !== null && (typeof maxAbsoluteMs !== 'number' || !Number.isFinite(maxAbsoluteMs) || maxAbsoluteMs <= 0))) {
    return { passed: false, baseMedian: null, headMedian: null, delta: null, pctChange: null, reason: 'invalid_budget', summary: 'perf budget parameters invalid' };
  }
  const validArr = arr => {
    if (!Array.isArray(arr) || arr.length === 0) return false;
    for (let i = 0; i < arr.length; i += 1) {
      if (!Object.hasOwn(arr, i)) return false;
      const v = arr[i];
      if (typeof v !== 'number' || !Number.isFinite(v) || v < 0) return false;
    }
    return true;
  };
  if (!validArr(baseSamples) || !validArr(headSamples)) {
    return { passed: false, baseMedian: null, headMedian: null, delta: null, pctChange: null, reason: 'invalid_samples', summary: 'perf samples missing or non-numeric' };
  }
  const baseMedian = medianOf(baseSamples), headMedian = medianOf(headSamples);
  const delta = headMedian - baseMedian;
  const pctChange = baseMedian > 0 ? (delta / baseMedian) * 100 : (delta > 0 ? Infinity : 0);
  const unit = metric === 'duration_ms' ? 'ms' : '';
  const fmt = v => (Number.isInteger(v) ? `${v}${unit}` : `${v.toFixed(1)}${unit}`);
  const pctText = Number.isFinite(pctChange) ? `${pctChange >= 0 ? '+' : ''}${pctChange.toFixed(1)}%` : '+inf%';
  if (maxAbsoluteMs !== null && headMedian > maxAbsoluteMs) {
    return { passed: false, baseMedian, headMedian, delta, pctChange, reason: 'exceeded_absolute_budget', summary: `base=${fmt(baseMedian)} head=${fmt(headMedian)} (${pctText}, max=${fmt(maxAbsoluteMs)}): REGRESSION (exceeded absolute budget)` };
  }
  const overNoise = delta > minDeltaMs;
  const overPct = baseMedian > 0 ? pctChange > maxRegressionPct : overNoise;
  if (overNoise && overPct) {
    return { passed: false, baseMedian, headMedian, delta, pctChange, reason: 'exceeded_regression_budget', summary: `base=${fmt(baseMedian)} head=${fmt(headMedian)} (${pctText}, budget <= +${maxRegressionPct}% & delta > ${fmt(minDeltaMs)}): REGRESSION` };
  }
  return { passed: true, baseMedian, headMedian, delta, pctChange, reason: 'ok', summary: `base=${fmt(baseMedian)} head=${fmt(headMedian)} (${pctText}, budget <= +${maxRegressionPct}%): PASS` };
}
export function matchVerifyPaths(verifyConfig, touchedFiles = [], { root = null, baseSha = null, baseRoot = null, testpaths = null } = {}) {
  const cleanFiles = [...new Set((touchedFiles ?? []).filter(f => typeof f === 'string' && f.trim()).map(f => f.replace(/^\.\//, '')))].sort();
  const matched = [];
  const coveredFiles = new Set();
  for (const recipe of verifyConfig?.paths ?? []) {
    const matchedFiles = cleanFiles.filter(f => recipe.matchers.some(m => m.test(f)));
    if (matchedFiles.length > 0) {
      matched.push({ ...recipe, matchedFiles });
      for (const f of matchedFiles) coveredFiles.add(f);
    }
  }
  for (const suite of verifyConfig?.evidence ?? []) {
    if (Array.isArray(suite.matchers) && suite.matchers.length > 0) {
      for (const f of cleanFiles) {
        if (suite.matchers.some(m => m.test(f))) coveredFiles.add(f);
      }
    }
  }
  const extraTestDirs = Array.isArray(testpaths)
    ? testpaths
    : (baseSha && root ? readPytestTestpaths(root, { gitRef: baseSha }) : (baseRoot ? readPytestTestpaths(baseRoot) : (root ? readPytestTestpaths(root) : [])));
  const isExemptManifest = f => {
    if (f !== 'pyproject.toml' || !root || (!baseSha && !baseRoot)) return false;
    let baseRaw = null;
    if (baseSha) {
      const baseRes = spawnSync('git', ['show', `${baseSha}:pyproject.toml`], { cwd: root, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] });
      baseRaw = baseRes.status === 0 ? baseRes.stdout : null;
    } else if (baseRoot) {
      baseRaw = readSafeUtf8(baseRoot, 'pyproject.toml');
    }
    return isNonProductionPyprojectEdit(baseRaw, readSafeUtf8(root, 'pyproject.toml'));
  };
  const changedSurfaces = cleanFiles.filter(f => isProductionSurfaceFile(f) && !isConfiguredTestPath(f, extraTestDirs) && !isExemptManifest(f));
  return { matched, changedSurfaces, unmappedSurfaces: changedSurfaces.filter(f => !coveredFiles.has(f)) };
}

function defaultProbeCapability(cap, { env = process.env, isTTY } = {}) {
  if (cap === 'tty') return typeof isTTY === 'boolean' ? isTTY : Boolean(process.stdout?.isTTY || process.stdin?.isTTY);
  if (cap === 'docker') return spawnSync('docker', ['info', '--format', '{{.ServerVersion}}'], { encoding: 'utf8', timeout: 3000, stdio: ['ignore', 'pipe', 'ignore'] }).status === 0;
  if (cap === 'browser') {
    if (env.CHROME_PATH && existsSync(env.CHROME_PATH)) return true;
    if (env.PLAYWRIGHT_BROWSERS_PATH && existsSync(env.PLAYWRIGHT_BROWSERS_PATH)) return true;
    return ['/Applications/Google Chrome.app/Contents/MacOS/Google Chrome', '/usr/bin/google-chrome', '/usr/bin/chromium', '/usr/bin/chromium-browser'].some(existsSync);
  }
  if (cap === 'ios-simulator') {
    return process.platform === 'darwin' && spawnSync('xcrun', ['simctl', 'list', 'devices'], { encoding: 'utf8', timeout: 3000, stdio: ['ignore', 'pipe', 'ignore'] }).status === 0;
  }
  if (cap.startsWith('account:')) {
    const dir = join(env.HOME || homedir(), '.config', 'pdd');
    const raw = readSafeUtf8(dir, 'autopilot-test-env.json');
    if (!raw) return false;
    try {
      const parsed = JSON.parse(raw);
      const acct = cap.slice('account:'.length);
      return Boolean(parsed && typeof parsed === 'object' && (Object.hasOwn(parsed, acct) || Object.hasOwn(parsed, cap)));
    } catch { return false; }
  }
  return false;
}

export function detectHostCapabilities(requiredNeeds = [], { env = process.env, capabilities, probe, isTTY } = {}) {
  const available = new Set();
  const explicitFalse = new Set();
  if (typeof env?.PDD_CAPABILITIES === 'string' && env.PDD_CAPABILITIES.trim()) {
    for (const part of env.PDD_CAPABILITIES.split(',').map(s => s.trim()).filter(Boolean)) {
      if (part.startsWith('!')) {
        const cap = part.slice(1);
        available.delete(cap);
        explicitFalse.add(cap);
      } else {
        explicitFalse.delete(part);
        available.add(part);
      }
    }
  }
  if (Array.isArray(capabilities) || capabilities instanceof Set) {
    for (const cap of capabilities) {
      if (typeof cap === 'string' && cap.trim()) {
        const c = cap.trim();
        explicitFalse.delete(c);
        available.add(c);
      }
    }
  } else if (capabilities && typeof capabilities === 'object') {
    for (const [k, v] of Object.entries(capabilities)) {
      if (v) {
        explicitFalse.delete(k);
        available.add(k);
      } else {
        available.delete(k);
        explicitFalse.add(k);
      }
    }
  }

  const probeFn = typeof probe === 'function' ? probe : (cap => defaultProbeCapability(cap, { env, isTTY }));
  const checked = {};
  for (const cap of new Set(requiredNeeds)) {
    if (explicitFalse.has(cap)) { checked[cap] = false; continue; }
    if (available.has(cap)) { checked[cap] = true; continue; }
    const found = (capabilities !== undefined && typeof probe !== 'function') ? false : Boolean(probeFn(cap));
    checked[cap] = found;
    if (found) available.add(cap);
  }
  return { available, checked };
}

export function matchCapabilities(needs = [], capabilityState) {
  const avail = capabilityState?.available instanceof Set ? capabilityState.available : new Set(capabilityState ?? []);
  const missing = needs.filter(cap => !avail.has(cap));
  return { satisfied: missing.length === 0, missing };
}

const INTEGRATION_SCOPE_RE = /^(?:integration|cross[-_]?part|journey|e2e|end[-_]?to[-_]?end)$/i;
const INTEGRATION_LABEL_RE = /\b(?:integration|cross[-_\s]?part|journey|end[-_\s]?to[-_\s]?end|e2e)\b/i;
const IGNORED_PART_NAMES = new Set(['', '-', '*', 'all']);
const PLAN_PART_COLS = new Set(['part', 'service', 'app', 'component', 'module']);
const PLAN_FOLDER_COLS = new Set(['folder', 'path', 'dir', 'directory', 'root']);
const PLAN_FROM_COLS = new Set(['from', 'consumer']);
const PLAN_TO_COLS = new Set(['to', 'provider']);
const escapeRegex = s => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

function parseSectionTableRows(text, sectionName) {
  const sec = findSectionLines(text, sectionName, { caseInsensitive: true });
  if (!sec) return { heading: null, rows: [], section: null };
  const tableLines = sec.lines
    .filter(item => /^\s*\|/.test(item.text))
    .map(item => tableCells(item.text));
  const heading = tableLines.shift() ?? null;
  const rows = heading
    ? tableLines.filter(cells => !isSeparatorRow(cells))
    : [];
  return { heading, rows, section: sec };
}

function extractProductPartsFromPlan(planText, mapText = '') {
  const partSet = new Set();
  const folderByPart = new Map();
  const addPart = (raw, folder = '') => {
    const name = clean(raw);
    if (!name || IGNORED_PART_NAMES.has(name.toLowerCase())) return;
    partSet.add(name);
    const cleanFolder = clean(folder).replace(/^\.\//, '').replace(/\/+$/, '');
    if (cleanFolder && !folderByPart.has(name)) folderByPart.set(name, cleanFolder);
  };

  for (const text of [mapText, planText]) {
    if (!text) continue;
    const partsTable = parseSectionTableRows(text, 'Parts');
    if (partsTable.heading) {
      const pIdx = partsTable.heading.findIndex(c => PLAN_PART_COLS.has(c.toLowerCase()));
      const fIdx = partsTable.heading.findIndex(c => PLAN_FOLDER_COLS.has(c.toLowerCase()));
      if (pIdx >= 0) {
        for (const cells of partsTable.rows) addPart(cells[pIdx], fIdx >= 0 ? cells[fIdx] : '');
      }
    }
    if (partsTable.section) {
      for (const item of partsTable.section.lines) {
        const bm = /^[ \t]*(?:[-*+]|\d+[.)])[ \t]+(.+)$/.exec(item.text);
        if (!bm) continue;
        const body = bm[1].trim();
        const lead = /^(?:\*\*`?([a-zA-Z0-9][a-zA-Z0-9_-]*)`?\*\*|`([a-zA-Z0-9][a-zA-Z0-9_-]*)`)/.exec(body);
        if (!lead) continue;
        const partName = lead[1] ?? lead[2];
        const rest = body.slice(lead[0].length);
        const folderMatch = /^\s*\(\s*`?([^)`\r\n]+?)`?\s*\)/.exec(rest);
        addPart(partName, folderMatch ? folderMatch[1] : '');
      }
    }
  }

  const runsTable = parseSectionTableRows(planText, 'Runs');
  if (runsTable.heading) {
    const pIdx = runsTable.heading.findIndex(c => PLAN_PART_COLS.has(c.toLowerCase()));
    const sharedIdx = runsTable.heading.findIndex(c => SHARED_SURFACE_COLS.has(c.toLowerCase()));
    for (const cells of runsTable.rows) {
      if (pIdx >= 0) for (const token of csv(cells[pIdx])) addPart(token);
      if (sharedIdx >= 0) for (const token of csv(cells[sharedIdx])) addPart(token);
    }
  }

  const promptsTable = parseSectionTableRows(planText, 'Prompts');
  if (promptsTable.heading) {
    const pIdx = promptsTable.heading.findIndex(c => PLAN_PART_COLS.has(c.toLowerCase()));
    if (pIdx >= 0) {
      for (const cells of promptsTable.rows) addPart(cells[pIdx]);
    }
  }

  if (partSet.size === 0) {
    const boundariesTable = parseSectionTableRows(planText, 'Boundaries');
    if (boundariesTable.heading) {
      const fromIdx = boundariesTable.heading.findIndex(c => PLAN_FROM_COLS.has(c.toLowerCase()));
      const toIdx = boundariesTable.heading.findIndex(c => PLAN_TO_COLS.has(c.toLowerCase()));
      for (const cells of boundariesTable.rows) {
        if (fromIdx >= 0) for (const token of csv(cells[fromIdx])) addPart(token);
        if (toIdx >= 0) for (const token of csv(cells[toIdx])) addPart(token);
      }
    }
  }

  return { parts: [...partSet].sort(), folderByPart };
}

function hasContractMarkdownFiles(realRoot) {
  const contractsDir = join(realRoot, 'contracts');
  try {
    const st = lstatSync(contractsDir);
    if (st.isSymbolicLink() || !st.isDirectory()) return false;
    const walk = (dir, depth) => {
      if (depth > 3) return false;
      for (const entry of readdirSync(dir, { withFileTypes: true })) {
        if (entry.isSymbolicLink() || entry.name.startsWith('.')) continue;
        if (entry.isFile() && /\.md$/i.test(entry.name)) return true;
        if (entry.isDirectory() && walk(join(dir, entry.name), depth + 1)) return true;
      }
      return false;
    };
    return walk(contractsDir, 0);
  } catch {
    return false;
  }
}

function listMultiPartCandidateSubdirs(realRoot) {
  const found = [];
  for (const base of ['prompts', 'src', 'services']) {
    const abs = join(realRoot, base);
    try {
      const st = lstatSync(abs);
      if (st.isSymbolicLink() || !st.isDirectory()) continue;
      const subs = [];
      for (const entry of readdirSync(abs, { withFileTypes: true })) {
        if (entry.isSymbolicLink() || !entry.isDirectory() || entry.name.startsWith('.') || entry.name === '__pycache__') continue;
        subs.push(`${base}/${entry.name}`);
      }
      if (subs.length >= 2) return subs.sort();
      found.push(...subs);
    } catch {
      // absent
    }
  }
  return [];
}

function recipeCoversCrossPartIntegration(recipe, parts, folderByPart) {
  if (!recipe || typeof recipe !== 'object') return false;
  if (typeof recipe.scope === 'string' && INTEGRATION_SCOPE_RE.test(recipe.scope.trim())) return true;
  if (INTEGRATION_LABEL_RE.test(`${recipe.id ?? ''} ${recipe.name ?? ''}`)) return true;
  const globs = Array.isArray(recipe.when) ? recipe.when : [];
  if (globs.some(g => /(?:^|\/)product\/(?:plan\.md|\*+)/i.test(String(g ?? '').trim()))) return true;
  const coveredParts = new Set();
  for (const part of parts) {
    const folder = folderByPart.get(part) || '';
    const partSegRe = new RegExp(`(?:^|/)${escapeRegex(part)}(?:/|$)`, 'i');
    const folderRe = folder ? new RegExp(`(?:^|/)${escapeRegex(folder)}(?:/|$)`, 'i') : null;
    if (globs.some(g => {
      const cleanGlob = String(g ?? '').trim().replace(/^\.\//, '');
      return partSegRe.test(cleanGlob) || (folderRe && folderRe.test(cleanGlob));
    })) {
      coveredParts.add(part);
    }
  }
  return coveredParts.size >= 2;
}

/**
 * #3575 Multi-part integration guard: when product/plan.md defines >=2 distinct product parts
 * and pdd.json verify.paths declares no unmocked cross-part integration recipe, emit a 4-part Not proved reason.
 * Also fails closed when product/plan.md + (product/map.md or contracts/*.md) exist alongside >=2 subdirs
 * under prompts/, src/, or services/ yet fewer than 2 parts could be parsed.
 */
export function inspectMultiPartIntegrationGuard(root, verifyConfig, { executedPathResults = null, changedSurfaces = null } = {}) {
  const cleanRes = { applicable: false, parts: [], covered: true, reason: null };
  if (!root || typeof root !== 'string') return cleanRes;
  let realRoot;
  try { realRoot = realpathSync(root); } catch { return cleanRes; }
  const planText = readSafeUtf8(realRoot, 'product/plan.md');
  if (!planText || !planText.trim()) return cleanRes;
  const mapText = readSafeUtf8(realRoot, 'product/map.md') ?? '';
  const { parts, folderByPart } = extractProductPartsFromPlan(planText, mapText);
  if (parts.length < 2) {
    const hasMap = Boolean(mapText.trim());
    const hasContracts = hasContractMarkdownFiles(realRoot);
    const subdirs = listMultiPartCandidateSubdirs(realRoot);
    if (subdirs.length >= 2 && (parts.length === 0 || hasMap || hasContracts)) {
      const detail = formatTeachingDetail({
        invariant: `product/plan.md exists alongside >=2 subdirectories (${subdirs.slice(0, 4).join(', ')}), yet only ${parts.length} product part(s) could be parsed`,
        fix: 'Format product/map.md "## Parts" as a "| Part | Folder | What it is |" table (or bullet list) and product/plan.md "## Runs" with a "Part" column so multi-part integration checks can verify wiring',
        rerun: 'pdd prove',
      });
      return {
        applicable: true,
        parts,
        covered: false,
        reason: `product/plan.md:1 [multi-part-plan-unparseable] ${detail}`,
      };
    }
    return { applicable: false, parts, covered: true, reason: null };
  }
  const recipes = Array.isArray(verifyConfig?.paths) ? verifyConfig.paths : [];
  const integrationRecipes = recipes.filter(recipe => recipeCoversCrossPartIntegration(recipe, parts, folderByPart));
  if (integrationRecipes.length === 0) {
    const detail = formatTeachingDetail({
      invariant: `multi-part product has >=2 parts in product/plan.md (${parts.join(', ')}) but no unmocked cross-part integration recipe in pdd.json verify.paths`,
      fix: `Add a verify.paths recipe in pdd.json with "scope": "integration" (covering ${parts.slice(0, 2).join(' and ')} or product/plan.md) that runs an unmocked cross-part integration test`,
      rerun: 'pdd prove',
    });
    return {
      applicable: true,
      parts,
      covered: false,
      reason: `pdd.json:1 [multi-part-integration-missing] ${detail}`,
    };
  }
  if (Array.isArray(executedPathResults) && Array.isArray(changedSurfaces) && changedSurfaces.length > 0) {
    const integrationIds = new Set(integrationRecipes.map(r => r.id));
    const ranIntegration = executedPathResults.some(r => integrationIds.has(r.id) && r.status === 'proved');
    if (!ranIntegration) {
      const detail = formatTeachingDetail({
        invariant: `multi-part product (${parts.join(', ')}) changed production surfaces (${changedSurfaces.join(', ')}) without executing a passing cross-part integration recipe (${[...integrationIds].join(', ')})`,
        fix: 'Expand the cross-part integration recipe `when` globs in pdd.json so it executes for touched product surfaces',
        rerun: 'pdd prove',
      });
      return {
        applicable: true,
        parts,
        covered: false,
        reason: `pdd.json:1 [multi-part-integration-not-executed] ${detail}`,
      };
    }
  }
  return { applicable: true, parts, covered: true, reason: null };
}

export function classifyVerifyPathTier(recipe) {
  const explicit = typeof recipe?.tier === 'string' ? recipe.tier.trim().toLowerCase() : '';
  if (PROOF_TIERS.has(explicit)) return explicit;
  const scope = typeof recipe?.scope === 'string' ? recipe.scope.trim().toLowerCase() : '';
  if (scope === 'adversarial' || scope === 'break-it') return 'adversarial';
  if (scope === 'simulated' || scope === 'unit') return 'simulated';
  return 'real-host';
}

function summarizeTierGroup(label, { testResult = null, paths = [] } = {}) {
  const runs = [];
  let hasFailed = false;
  let hasProved = false;
  let hasNotProved = false;

  if (testResult) {
    runs.push(testResult.command);
    if (testResult.timedOut || testResult.stuck || testResult.notProved || testResult.hardSetupFailure) hasNotProved = true;
    else if (testResult.ok) hasProved = true;
    else hasFailed = true;
  }
  for (const entry of paths) {
    runs.push(entry.id);
    if (entry.status === 'failed') hasFailed = true;
    else if (entry.status === 'proved') hasProved = true;
    else hasNotProved = true;
  }

  const status = hasFailed ? 'Failed' : (hasProved && !hasNotProved ? 'Proved' : 'Not proved');
  return { label, status, runs };
}

export function summarizeProofTiers({ testResult = null, pathResults = [], evidenceResults = [] } = {}) {
  const list = [
    ...(Array.isArray(pathResults) ? pathResults : []),
    ...(Array.isArray(evidenceResults) ? evidenceResults : []),
  ];
  const simulatedPaths = [];
  const realHostPaths = [];
  const adversarialPaths = [];
  for (const entry of list) {
    const tier = classifyVerifyPathTier(entry);
    if (tier === 'adversarial') adversarialPaths.push(entry);
    else if (tier === 'simulated') simulatedPaths.push(entry);
    else realHostPaths.push(entry);
  }
  return {
    simulated: summarizeTierGroup('simulated', { testResult, paths: simulatedPaths }),
    realHost: summarizeTierGroup('real-host run', { paths: realHostPaths }),
    adversarial: summarizeTierGroup('adversarial run', { paths: adversarialPaths }),
  };
}

export function formatProofTiersLine(proofTiers) {
  const tiers = proofTiers || summarizeProofTiers();
  return `Proof tiers: ${tiers.simulated.label}=${tiers.simulated.status}, ${tiers.realHost.label}=${tiers.realHost.status}, ${tiers.adversarial.label}=${tiers.adversarial.status}`;
}
