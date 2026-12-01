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
const MAX_EVIDENCE_SUITES = 20;
const PROOF_TIERS = new Set(['simulated', 'real-host', 'adversarial']);
const EVIDENCE_JUDGES = new Set(['expect', 'same', 'flip', 'upgrade']);
const EVIDENCE_CONTROL_MUST = new Set(['red', 'same']);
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
  const empty = { configured: false, source: sourcePath, test: null, report: null, formalCommand: null, mutationCommand: null, requiredTiers: [], evidence: [], paths: [], errors: [] };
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
  return {
    configured: Boolean(test || report || formalCommand || mutationCommand || requiredTiers.length || evidence.length || paths.length || errors.length),
    source: sourcePath,
    test,
    report,
    formalCommand,
    mutationCommand,
    requiredTiers,
    evidence,
    paths,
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
    return { configured: true, source: sourcePath, test: null, report: null, formalCommand: null, mutationCommand: null, requiredTiers: [], evidence: [], paths: [], errors: [`${sourcePath}: invalid JSON.`], loadStatus: 'invalid' };
  }
}

export function matchVerifyEvidence(verifyConfig, touchedFiles = []) {
  const cleanFiles = [...new Set((touchedFiles ?? []).filter(f => typeof f === 'string' && f.trim()).map(f => f.replace(/^\.\//, '')))].sort();
  const matched = [];
  for (const suite of verifyConfig?.evidence ?? []) {
    if (!Array.isArray(suite.matchers) || suite.matchers.length === 0) {
      matched.push({ ...suite, matchedFiles: [] });
      continue;
    }
    const matchedFiles = cleanFiles.filter(f => suite.matchers.some(m => m.test(f)));
    if (matchedFiles.length > 0) matched.push({ ...suite, matchedFiles });
  }
  return matched;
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
