// Prompt: prompts/cli/client-jit-host.prompt.md

import { createHash } from 'node:crypto';
import { lstatSync, readdirSync, readFileSync } from 'node:fs';
import { join, posix } from 'node:path';
import { parseJson, stringifyJson } from './module-host.mjs';
import { isExcludedPromptSvgPath } from './runtime-runner.mjs';
import {
  RuntimeScopeError,
  allowsUploadPath,
  checkRegularNoSymlink,
  emitLegacySourceWarningOnce,
  isProtectedUploadPath,
  loadPhysicalWorkspaceAllowedPaths,
  loadRuntimeInclude,
  loadRuntimeUploadPolicy,
} from './runtime-scope.mjs';

export const VECTOR_DIRS = Object.freeze(['test/client-jit', 'tests/client-jit']);
const SCENARIO_DIRS = ['test/runtime', 'tests/runtime', 'tests'];
const CASE_PATH = /(?:^|\/)(?:test|tests|user_stories)\//;
const SCENARIO_PATH = /(?:^|\/)(?:tests?\/runtime|tests)\//;
const NON_SCENARIO_DIR = /(?:^|\/)(?:fixtures|__fixtures__|mocks|__mocks__|snapshots|__snapshots__|data|testdata|golden|cassettes)\//i;
const VECTOR_PATH = /(?:^|\/)tests?\/client-jit\//;
const isScenarioPath = path => path.endsWith('.json') && SCENARIO_PATH.test(path)
  && !VECTOR_PATH.test(path) && !NON_SCENARIO_DIR.test(path);
const FILE_BYTES = 1024 * 1024;
const CONTRACT_CAP_BYTES = 64 * 1024;
const CAPTURE_BYTES = 32 * 1024 * 1024;
const UNSUPPORTED_WORLD_DIRECTIVES = new Set([
  '$seed', '$contract', '$simulation', '$ref', '$use', '$from', '$json', '$step', '$step_result',
]);
const ALLOWED_STEP_KEYS = new Set([
  'step_id', 'entry_path', 'operation', 'input', 'checks', 'expected_error', 'simulation_overrides', 'model',
  'target', 'id', 'op', 'error', 'from', 'patch', 'set',
]);
// Local comparison records (#4268), written beside staged tests by migration-batch.mjs. They hold what
// the original code did beyond its outcome: starting and final resources, effects and the call trace.
const LOCAL_COMPARISON_ROOT = '.pdd/local-comparison';
const LOCAL_COMPARISON_SCHEMA = 'pdd.local-comparison.v1';
const plainObject = value => value !== null && typeof value === 'object' &&
  [null, Object.prototype].includes(Object.getPrototypeOf(value));
const put = (obj, key, value) => Object.defineProperty(obj, key, {
  value, enumerable: true, configurable: true, writable: true,
});

function findUnsupportedWorldDirective(value) {
  if (Array.isArray(value)) {
    for (const item of value) {
      const found = findUnsupportedWorldDirective(item);
      if (found) return found;
    }
    return null;
  }
  if (!plainObject(value)) return null;
  for (const [key, item] of Object.entries(value)) {
    if (UNSUPPORTED_WORLD_DIRECTIVES.has(key)) return key;
    const found = findUnsupportedWorldDirective(item);
    if (found) return found;
  }
  return null;
}


function cloneJson(value) {
  if (Array.isArray(value)) return value.map(cloneJson);
  if (plainObject(value)) {
    const out = {};
    for (const [key, item] of Object.entries(value)) put(out, key, cloneJson(item));
    return out;
  }
  return value;
}

function seedError(code, consumer, target, detail, chain = []) {
  const message = `${consumer}: ${target}: ${detail}${chain.length ? ` (${chain.join(' -> ')})` : ''}`;
  return Object.assign(new Error(message.slice(0, 4000)), { code });
}

function decodeJsonPointer(pointer, onInvalid) {
  if (pointer === '') return [];
  if (typeof pointer !== 'string' || !pointer.startsWith('/') || /~(?:[^01]|$)/.test(pointer)) onInvalid();
  return pointer.slice(1).split('/').map(token => token.replaceAll('~1', '/').replaceAll('~0', '~'));
}

function hasMember(value, key) {
  return (plainObject(value) || Array.isArray(value)) && Object.hasOwn(value, key)
    && (!Array.isArray(value) || /^(?:0|[1-9][0-9]*)$/.test(key));
}

function validateSeedRefPath(requested, consumer = 'scenario', chain = []) {
  if (typeof requested !== 'string') {
    throw seedError('seed-invalid', consumer, String(requested), 'reference must be a string', chain);
  }
  const hash = requested.indexOf('#');
  const targetPath = hash < 0 ? requested : requested.slice(0, hash);
  if (!targetPath || /^[~/]|^[a-z][a-z0-9+.-]*:/i.test(targetPath) || /[\\\x00-\x1f\x7f]/.test(targetPath)
      || targetPath.split('/').some(part => !part || part === '.' || part === '..' || part.toLowerCase() === '.git')
      || isProtectedUploadPath(targetPath)) {
    throw seedError('contract-unsafe', consumer, requested, 'use a safe repository-root path', chain);
  }
  if (hash >= 0 || !targetPath.endsWith('.json')) {
    throw seedError('seed-invalid', consumer, requested, 'seed must name a JSON file without a fragment', chain);
  }
  return targetPath;
}

function readFileText(files, targetPath) {
  if (!(files instanceof Map) || !files.has(targetPath)) return null;
  const raw = files.get(targetPath);
  if (typeof raw === 'string') return raw;
  if (raw instanceof Uint8Array) return Buffer.from(raw).toString('utf8');
  return null;
}

function resolveWorldSeed(value, consumer, files, chain = []) {
  if (!plainObject(value)) {
    throw seedError('seed-invalid', consumer, '/initial_world', 'initial_world must be a JSON object', chain);
  }
  if (!Object.hasOwn(value, '$seed')) {
    const unsupported = findUnsupportedWorldDirective(value);
    if (unsupported) {
      throw seedError('seed-unsupported', consumer, unsupported,
        `unsupported initial_world directive ${unsupported}`, chain);
    }
    return cloneJson(value);
  }
  if (typeof value.$seed !== 'string'
      || Object.keys(value).some(key => !['$seed', 'set'].includes(key))
      || (Object.hasOwn(value, 'set') && !plainObject(value.set))) {
    throw seedError('seed-invalid', consumer, String(value.$seed), 'invalid shared world or overrides', chain);
  }
  const requested = value.$seed;
  const seedPath = validateSeedRefPath(requested, consumer, chain);
  const text = readFileText(files, seedPath);
  if (text === null) {
    throw seedError('contract-missing', consumer, requested, `missing file ${seedPath}`, chain);
  }
  let selected;
  try { selected = parseJson(text); }
  catch { throw seedError('contract-invalid', consumer, requested, 'file contains invalid JSON', chain); }
  if (!plainObject(selected)) {
    throw seedError('seed-invalid', consumer, requested, 'selected value must be an object', chain);
  }
  const canonical = `${seedPath}#`;
  if (chain.includes(canonical)) {
    throw seedError('contract-cycle', consumer, requested, 'reference cycle', [...chain, canonical]);
  }
  let world = resolveWorldSeed(selected, consumer, files, [...chain, canonical]);
  world = cloneJson(world);
  for (const raw of Object.keys(value.set ?? {})) {
    const replacement = value.set[raw];
    const invalid = () => {
      throw seedError('seed-invalid', consumer, requested, `invalid override pointer ${raw}`, chain);
    };
    const tokens = decodeJsonPointer(raw, invalid);
    if (!tokens.length) {
      if (!plainObject(replacement)) invalid();
      world = cloneJson(replacement);
      continue;
    }
    let parent = world;
    for (const key of tokens.slice(0, -1)) {
      if (!hasMember(parent, key)) invalid();
      parent = parent[key];
    }
    const key = tokens.at(-1);
    if (!plainObject(parent) && !Array.isArray(parent)) invalid();
    if (Array.isArray(parent) && !hasMember(parent, key)) invalid();
    put(parent, key, cloneJson(replacement));
  }
  const unsupported = findUnsupportedWorldDirective(world);
  if (unsupported) {
    throw seedError('seed-unsupported', consumer, unsupported,
      `unsupported initial_world directive ${unsupported}`, chain);
  }
  return world;
}

function scenarioError(code, section, message) {
  return Object.assign(new Error(`${section}: ${message}`), { code, section });
}

function mergePatch(target, patch) {
  if (!plainObject(patch)) return cloneJson(patch);
  const result = plainObject(target) ? cloneJson(target) : {};
  for (const [key, value] of Object.entries(patch)) {
    if (value === null) {
      delete result[key];
    } else if (Object.hasOwn(result, key)) {
      put(result, key, mergePatch(result[key], value));
    } else {
      put(result, key, mergePatch({}, value));
    }
  }
  return result;
}

function decodeCompactPointer(pointer, section) {
  if (pointer === '') return [];
  if (typeof pointer !== 'string' || !pointer.startsWith('/')) {
    throw scenarioError('invalid-seed', section, `Invalid JSON Pointer "${pointer}"; pointers must be "" or start with "/".`);
  }
  if (/~(?:[^01]|$)/.test(pointer)) {
    throw scenarioError('invalid-seed', section, `Invalid JSON Pointer escape in "${pointer}".`);
  }
  return pointer.slice(1).split('/').map(token => token.replaceAll('~1', '/').replaceAll('~0', '~'));
}

function applyPointerSet(base, setVal, section) {
  if (!plainObject(setVal)) {
    throw scenarioError('invalid-seed', section, '"set" overrides must be a JSON object mapping JSON Pointers to values.');
  }
  let current = cloneJson(base);
  for (const [rawPointer, replacement] of Object.entries(setVal)) {
    const tokens = decodeCompactPointer(rawPointer, section);
    if (!tokens.length) {
      current = cloneJson(replacement);
      continue;
    }
    let holder = current;
    for (const token of tokens.slice(0, -1)) {
      if (Array.isArray(holder)) {
        if (!/^\d+$/.test(token)) {
          throw scenarioError('invalid-seed', section, `JSON Pointer "${rawPointer}" index "${token}" is out of bounds.`);
        }
        const idx = Number(token);
        if (!Number.isSafeInteger(idx) || idx >= holder.length) {
          throw scenarioError('invalid-seed', section, `JSON Pointer "${rawPointer}" index "${token}" is out of bounds.`);
        }
        holder = holder[idx];
      } else if (plainObject(holder)) {
        if (!Object.hasOwn(holder, token) || (!plainObject(holder[token]) && !Array.isArray(holder[token]))) {
          put(holder, token, {});
        }
        holder = holder[token];
      } else {
        throw scenarioError('invalid-seed', section, `JSON Pointer "${rawPointer}" cannot traverse scalar at "${token}".`);
      }
    }
    const last = tokens.at(-1);
    if (Array.isArray(holder)) {
      if (last === '-') {
        holder.push(cloneJson(replacement));
      } else if (/^\d+$/.test(last)) {
        const idx = Number(last);
        if (!Number.isSafeInteger(idx) || idx > holder.length) {
          throw scenarioError('invalid-seed', section, `JSON Pointer "${rawPointer}" array index "${last}" is out of bounds.`);
        }
        if (idx === holder.length) holder.push(cloneJson(replacement));
        else holder[idx] = cloneJson(replacement);
      } else {
        throw scenarioError('invalid-seed', section, `JSON Pointer "${rawPointer}" array index "${last}" is out of bounds.`);
      }
    } else if (plainObject(holder)) {
      put(holder, last, cloneJson(replacement));
    } else {
      throw scenarioError('invalid-seed', section, `JSON Pointer "${rawPointer}" target parent is not an object or array.`);
    }
  }
  return current;
}

function normalizeErrorSpec(value) {
  if (plainObject(value) && Object.keys(value).length === 1 && typeof value.code === 'string' && value.code.trim()) {
    return value.code;
  }
  return value;
}

function hasStepResultRef(value) {
  if (Array.isArray(value)) return value.some(hasStepResultRef);
  if (!plainObject(value)) return false;
  return Object.hasOwn(value, '$step_result') || Object.values(value).some(hasStepResultRef);
}

function createMacroResolver(rawSeeds) {
  const resolvedSeeds = new Map();
  const stepInputs = new Map();

  function resolveSeed(name, chain, section) {
    const cleanName = name.startsWith('$seed.') ? name.slice(6) : name;
    if (!Object.hasOwn(rawSeeds, cleanName)) {
      const declared = Object.keys(rawSeeds);
      throw scenarioError(
        'invalid-seed',
        section,
        `Unknown seed "${name}". Declared seeds: ${declared.length ? declared.join(', ') : '(none)'}.`,
      );
    }
    if (resolvedSeeds.has(cleanName)) return cloneJson(resolvedSeeds.get(cleanName));
    if (chain.includes(cleanName)) {
      throw scenarioError('seed-cycle', section, `Seed reference cycle: ${[...chain, cleanName].join(' -> ')}.`);
    }
    const expanded = expandValue(rawSeeds[cleanName], `seeds.${cleanName}`, [...chain, cleanName]);
    resolvedSeeds.set(cleanName, cloneJson(expanded));
    return cloneJson(expanded);
  }

  function resolveBaseRef(raw, chain, section) {
    if (typeof raw !== 'string' || !raw.trim()) {
      throw scenarioError('invalid-seed', section, 'Reference target must be a nonblank seed or step name.');
    }
    if (raw.startsWith('step:')) {
      const stepId = raw.slice(5);
      if (!stepInputs.has(stepId)) {
        throw scenarioError('invalid-seed', section, `Unknown earlier step "${stepId}" in "${raw}".`);
      }
      return cloneJson(stepInputs.get(stepId));
    }
    if (raw.startsWith('$seed.') || Object.hasOwn(rawSeeds, raw)) {
      return resolveSeed(raw, chain, section);
    }
    if (stepInputs.has(raw)) return cloneJson(stepInputs.get(raw));
    throw scenarioError('invalid-seed', section, `Unknown seed or earlier step "${raw}".`);
  }

  function expandValue(value, section, chain = []) {
    if (Array.isArray(value)) {
      return value.map((item, idx) => expandValue(item, `${section}[${idx}]`, chain));
    }
    if (!plainObject(value)) return value;
    const keys = Object.keys(value);
    if (Object.hasOwn(value, '$json')) {
      if (keys.length !== 1) throw scenarioError('invalid-seed', section, '"$json" macro cannot have sibling keys.');
      return stringifyJson(expandValue(value.$json, `${section}.$json`, chain));
    }
    if (Object.hasOwn(value, '$step')) {
      if (keys.length !== 1) throw scenarioError('invalid-step-ref', section, '"$step" macro cannot have sibling keys.');
      const spec = value.$step;
      if (typeof spec === 'string' && spec.trim()) {
        const hash = spec.indexOf('#');
        const stepId = hash < 0 ? spec : spec.slice(0, hash);
        const ptr = hash < 0 ? '' : spec.slice(hash + 1);
        if (!stepId || (ptr && !ptr.startsWith('/'))) {
          throw scenarioError('invalid-step-ref', section, `Invalid "$step" reference "${spec}". Use "<step_id>" or "<step_id>#/pointer".`);
        }
        return { $step_result: { step_id: stepId, path: ptr } };
      }
      if (Array.isArray(spec) && spec.length === 2 && typeof spec[0] === 'string' && spec[0] && typeof spec[1] === 'string') {
        if (spec[1] && !spec[1].startsWith('/')) {
          throw scenarioError('invalid-step-ref', section, `Invalid "$step" pointer "${spec[1]}".`);
        }
        return { $step_result: { step_id: spec[0], path: spec[1] } };
      }
      throw scenarioError('invalid-step-ref', section, '"$step" must be "<step_id>", "<step_id>#/pointer", or ["<step_id>", "/pointer"].');
    }
    const macroKey = Object.hasOwn(value, '$use') ? '$use'
      : Object.hasOwn(value, '$from') ? '$from'
        : typeof value.$seed === 'string' && Object.hasOwn(rawSeeds, value.$seed) ? '$seed'
          : typeof value.$ref === 'string' && (Object.hasOwn(rawSeeds, value.$ref) || value.$ref.startsWith('$seed.') || value.$ref.startsWith('step:')) ? '$ref'
            : null;
    if (macroKey) {
      const extraKeys = keys.filter(key => key !== macroKey && key !== 'patch' && key !== 'set');
      if (extraKeys.length) {
        throw scenarioError(
          'invalid-seed',
          section,
          `"${macroKey}" allows only optional "patch" and "set" sibling keys (found ${extraKeys.map(key => `"${key}"`).join(', ')}).`,
        );
      }
      let current = resolveBaseRef(value[macroKey], chain, section);
      if (Object.hasOwn(value, 'patch')) {
        current = mergePatch(current, expandValue(value.patch, `${section}.patch`, chain));
      }
      if (Object.hasOwn(value, 'set')) {
        current = applyPointerSet(current, expandValue(value.set, `${section}.set`, chain), `${section}.set`);
      }
      return current;
    }
    const out = {};
    for (const [key, item] of Object.entries(value)) {
      put(out, key, expandValue(item, `${section}.${key}`, chain));
    }
    return out;
  }

  return {
    resolveBaseRef,
    expandValue,
    recordStepInput(stepId, input) {
      stepInputs.set(stepId, cloneJson(input));
    },
  };
}

const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');

// A local capture digest: SHA-256 over the sorted list of [path, SHA-256 of bytes].
export function captureDigest(sources) {
  const listing = [...sources].map(({ path, bytes }) => [path, sha256(bytes)])
    .sort(([a], [b]) => (a > b) - (a < b));
  return sha256(JSON.stringify(listing));
}

function walk(root, dir, out, accept, depth = 0, onSymlink = null) {
  if (depth > 12) return;
  let entries;
  try { entries = readdirSync(join(root, dir), { withFileTypes: true }); }
  catch { return; }
  for (const entry of entries.sort((a, b) => (a.name > b.name) - (a.name < b.name))) {
    if (entry.name.startsWith('.') || entry.name === 'node_modules' || entry.name === 'target') continue;
    const path = dir ? dir + '/' + entry.name : entry.name;
    if (entry.isSymbolicLink()) {
      if (onSymlink) onSymlink(path);
    } else if (entry.isDirectory()) {
      walk(root, path, out, accept, depth + 1, onSymlink);
    } else if (entry.isFile() && accept(path)) {
      out.add(path);
    }
  }
}

function readSource(root, path, maxBytes = FILE_BYTES) {
  try {
    if (!checkRegularNoSymlink(root, path).exists) return null;
    const stat = lstatSync(join(root, path));
    if (!stat.isFile() || stat.size > maxBytes) return null;
    return readFileSync(join(root, path));
  } catch {
    return null;
  }
}

// Read prompts, their linked contracts, Stories, scenarios and approved vectors from a PDD repo.
export function captureRepository(root) {
  const policy = loadRuntimeUploadPolicy(root);
  const workspaceAllowedPaths = policy.configured ? loadPhysicalWorkspaceAllowedPaths(root) : null;
  const includeInfo = loadRuntimeInclude(root, policy);
  if (includeInfo.warning) {
    emitLegacySourceWarningOnce(root, includeInfo.warning);
  }
  const allowPath = path => {
    if (!policy.configured) return true;
    if (!allowsUploadPath(policy, path, workspaceAllowedPaths).allowed) return false;
    return checkRegularNoSymlink(root, path).exists;
  };
  const onSymlink = policy.configured
    ? path => {
      if (allowsUploadPath(policy, path, workspaceAllowedPaths).allowed) {
        checkRegularNoSymlink(root, path);
      }
    }
    : null;
  const paths = new Set();
  if (Array.isArray(includeInfo.include)) {
    for (const incPath of includeInfo.include) {
      if (policy.configured) {
        const decision = allowsUploadPath(policy, incPath, workspaceAllowedPaths);
        if (!decision.allowed) {
          throw new RuntimeScopeError(
            'runtime-upload-outside-allowlist',
            `${incPath}: included path is blocked by pdd.json runtime upload policy (${decision.reason}).`,
          );
        }
      }
      checkRegularNoSymlink(root, incPath);
      paths.add(incPath);
    }
  }
  const rootDirs = new Set();
  if (policy.configured && policy.root) {
    rootDirs.add(policy.root.replace(/\/$/, ''));
  } else {
    rootDirs.add('');
    if (policy.configured && Array.isArray(policy.upload_allowlist)) {
      for (const pattern of policy.upload_allowlist) {
        const first = pattern.split('/')[0];
        if (first && !first.includes('*') && !first.includes('?')) {
          rootDirs.add(first);
        }
      }
    }
  }
  for (const prefix of rootDirs) {
    const sub = dir => (prefix ? `${prefix}/${dir}` : dir);
    walk(root, sub('prompts'), paths, path => path.endsWith('.prompt.md') && allowPath(path), 0, onSymlink);
    walk(root, sub('user_stories'), paths, path => path.endsWith('.md') && allowPath(path), 0, onSymlink);
    for (const dir of [...VECTOR_DIRS, ...SCENARIO_DIRS]) {
      walk(root, sub(dir), paths, path => path.endsWith('.json') && allowPath(path), 0, onSymlink);
    }
    if (prefix) {
      walk(root, prefix, paths, path =>
        (path.endsWith('.prompt.md') || path.endsWith('.md') || path.endsWith('.json'))
        && /(?:^|\/)(?:prompts|user_stories|tests?|client-jit)\//.test(path)
        && allowPath(path),
      0, onSymlink);
    }
  }
  const sources = new Map();
  let total = 0;
  const add = (path, maxBytes = FILE_BYTES) => {
    if (isExcludedPromptSvgPath(path) || sources.has(path) || !allowPath(path)) return;
    const bytes = readSource(root, path, maxBytes);
    if (!bytes || total + bytes.byteLength > CAPTURE_BYTES) return;
    total += bytes.byteLength;
    sources.set(path, bytes);
  };
  for (const path of paths) add(path);
  const pending = [...sources.keys()].filter(path => path.endsWith('.md'));
  while (pending.length) {
    const path = pending.pop();
    for (const edge of dependencyLinks(path, sources.get(path).toString('utf8'))) {
      if (!sources.has(edge.path) && !CASE_PATH.test(edge.path)) {
        add(edge.path, edge.path.endsWith('.prompt.md') ? FILE_BYTES : CONTRACT_CAP_BYTES);
        if (sources.has(edge.path) && edge.path.endsWith('.md')) pending.push(edge.path);
      }
    }
  }
  // Follow scenario-only shared starting world ($seed) dependencies recursively so base-only edits
  // change the capture digest and expandScenario resolves them identically to the Runtime Client.
  const pendingSeeds = [];
  const queuedSeeds = new Set();
  const enqueueSeed = (rawSeed, fromPath) => {
    if (typeof rawSeed !== 'string') return;
    let seedPath;
    try { seedPath = validateSeedRefPath(rawSeed, fromPath); } catch { return; }
    if (queuedSeeds.has(seedPath)) return;
    queuedSeeds.add(seedPath);
    pendingSeeds.push({ seedPath, rawSeed, fromPath });
  };
  for (const [path, bytes] of sources) {
    if (!isScenarioPath(path)) continue;
    let doc;
    try { doc = parseJson(bytes.toString('utf8')); } catch { continue; }
    if (!plainObject(doc) || !Array.isArray(doc.steps)) continue;
    if (plainObject(doc.initial_world) && Object.hasOwn(doc.initial_world, '$seed')
        && !(plainObject(doc.seeds) && typeof doc.initial_world.$seed === 'string' && Object.hasOwn(doc.seeds, doc.initial_world.$seed))) {
      enqueueSeed(doc.initial_world.$seed, path);
    }
  }
  while (pendingSeeds.length) {
    const { seedPath, rawSeed, fromPath } = pendingSeeds.pop();
    if (policy.configured) {
      if (!allowPath(seedPath)) continue;
    } else {
      let regular;
      try {
        regular = checkRegularNoSymlink(root, seedPath);
      } catch (error) {
        if (error?.code === 'runtime-upload-symlink') {
          throw seedError('contract-unsafe', fromPath, rawSeed, 'symbolic link');
        }
        throw seedError('contract-unsafe', fromPath, rawSeed, 'cannot safely read seed file');
      }
      if (!regular.exists) continue;
    }
    if (!sources.has(seedPath)) add(seedPath, FILE_BYTES);
    if (!sources.has(seedPath)) continue;
    let seedDoc;
    try { seedDoc = parseJson(sources.get(seedPath).toString('utf8')); } catch { continue; }
    if (plainObject(seedDoc) && Object.hasOwn(seedDoc, '$seed')) {
      enqueueSeed(seedDoc.$seed, seedPath);
    }
  }
  const list = [...sources].map(([path, bytes]) => ({ path, bytes }));
  return { sha256: captureDigest(list), sources: list, stories: scenarioStories(list) };
}

function scenarioStories(sources) {
  const stories = new Map();
  for (const { path, bytes } of sources) {
    if (!isScenarioPath(path)) continue;
    let scenario;
    try { scenario = parseJson(bytes.toString('utf8')); } catch { continue; }
    if (!plainObject(scenario) || !Array.isArray(scenario.steps)) continue;
    const slug = posix.basename(path, '.json').split('.')[0];
    const story = typeof scenario.story_path === 'string' ? scenario.story_path : 'user_stories/' + slug + '.md';
    if (!stories.has(story)) stories.set(story, []);
    stories.get(story).push(path);
  }
  return [...stories].map(([story_path, tests]) => ({ story_path, tests }));
}

export function dependencyLinks(path, text) {
  const lines = String(text).split(/\r?\n/);
  let inDeps = false;
  let fenceChar = null;
  let fenceLen = 0;
  const bodyLines = [];
  for (const line of lines) {
    const trimmed = line.trim();
    if (fenceChar) {
      let closeLen = 0;
      while (closeLen < trimmed.length && trimmed[closeLen] === fenceChar) closeLen += 1;
      if (closeLen >= fenceLen && trimmed.slice(closeLen).trim() === '') {
        fenceChar = null;
        fenceLen = 0;
      }
      continue;
    }
    const openFence = /^(`{3,}|~{3,})(.*)$/.exec(trimmed);
    if (openFence && !(openFence[1][0] === '`' && openFence[2].includes('`'))) {
      fenceChar = openFence[1][0];
      fenceLen = openFence[1].length;
      continue;
    }
    if (inDeps) {
      if (/^ {0,3}#{1,2}[ \t]+/.test(line)) break;
      const detailsEnd = /<\/details\s*>/i.exec(line);
      if (detailsEnd) {
        const before = line.slice(0, detailsEnd.index);
        if (before.trim()) bodyLines.push(before);
        break;
      }
      bodyLines.push(line);
    } else if (/^ {0,3}##[ \t]+dependencies[ \t]*$/i.test(line)) {
      inDeps = true;
    }
  }
  if (!bodyLines.length) return [];
  const body = bodyLines.join('\n');
  const edges = new Map();
  for (const [, label, href] of body.matchAll(/\[([^\]]+)\]\(([^)\s]+)\)/g)) {
    if (/^[a-z]+:/i.test(href) || href.startsWith('#')) continue;
    let decoded;
    try { decoded = decodeURIComponent(href.split(/[?#]/, 1)[0]); } catch { continue; }
    const target = posix.normalize(posix.join(posix.dirname(path), decoded));
    if (!target || target.startsWith('..') || target.startsWith('/') || isExcludedPromptSvgPath(target)) continue;
    if ([...edges.values()].some(edge => edge.path === target)) continue;
    const base = label.trim() || target;
    const name = edges.has(base) ? base + ' (' + target + ')' : base;
    edges.set(name, { name, path: target });
  }
  return [...edges.values()];
}

// Any JSON value the parser can give (bigint for large integers), up to 64 levels deep.
const jsonValue = (value, depth = 0) => depth <= 64 && (value === null || typeof value === 'string' ||
  typeof value === 'boolean' || typeof value === 'bigint' || (typeof value === 'number' && Number.isFinite(value)) ||
  (Array.isArray(value) ? value.every(item => jsonValue(item, depth + 1))
    : plainObject(value) && Object.values(value).every(item => jsonValue(item, depth + 1))));

function closure(root, sources) {
  const files = new Map();
  const pending = [root];
  while (pending.length) {
    const path = pending.pop();
    if (files.has(path)) continue;
    const dependencies = dependencyLinks(path, sources.get(path).toString('utf8'))
      .filter(edge => !CASE_PATH.test(edge.path))
      .map(edge => sources.has(edge.path) ? edge : { ...edge, optional: true });
    files.set(path, { path, kind: path.endsWith('.prompt.md') ? 'source' : 'contract', dependencies });
    for (const edge of dependencies) if (sources.has(edge.path)) pending.push(edge.path);
  }
  return [...files.values()];
}

function vectorSets(sources) {
  const sets = new Map();
  for (const [path, bytes] of sources) {
    if (!path.endsWith('.json') || !VECTOR_DIRS.some(dir => path.startsWith(dir + '/'))) continue;
    let value;
    try { value = parseJson(bytes.toString('utf8')); } catch { continue; }
    for (const set of Array.isArray(value) ? value : [value]) {
      if (!plainObject(set) || typeof set.entry_path !== 'string' || typeof set.operation !== 'string' ||
          !Array.isArray(set.vectors)) continue;
      const key = JSON.stringify([set.entry_path, set.operation]);
      const merged = sets.get(key) ?? { vectors: [], profile: undefined };
      merged.vectors.push(...set.vectors.filter(plainObject));
      if (Array.isArray(set.profile)) merged.profile = set.profile;
      if (Array.isArray(set.errors)) merged.errors = [...(merged.errors ?? []), ...set.errors];
      sets.set(key, merged);
    }
  }
  return sets;
}

// Story scenarios the person approved: the expanded form, or the compact form with numbered criteria.
const OPERATORS = { '=': 'equals', '==': 'equals', '!=': 'not_equals', '>=': 'at_least', '<=': 'at_most', '<': 'lt', '>': 'gt' };

function storyCriteria(text) {
  const normalized = String(text ?? '').replace(/\r\n?/g, '\n');
  const section = /^#{2,3}[ \t]+Acceptance(?:[ \t]+Criteria)?[ \t]*$([\s\S]*?)(?=^#{1,3}[ \t]+|(?![\s\S]))/im.exec(normalized);
  return section ? [...section[1].matchAll(/^\d+[.)]\s+(.+)$/gm)].map((match, index) => ({ id: 'AC' + (index + 1), text: match[1].trim() })) : [];
}

export function expandScenario(json, path, files) {
  if (!plainObject(json) || !Array.isArray(json.steps)) return null;
  if (Object.hasOwn(json, 'seeds') && !plainObject(json.seeds)) {
    throw scenarioError('invalid-seed', 'seeds', 'Top-level "seeds" must be a JSON object mapping seed names to values.');
  }
  const rawSeeds = json.seeds ?? {};
  const macros = createMacroResolver(rawSeeds);
  const consumer = typeof path === 'string' && path ? path : 'scenario';
  const expandedInitialWorld = Object.hasOwn(json, 'initial_world')
    ? macros.expandValue(json.initial_world, 'initial_world', [])
    : {};
  const initial_world = resolveWorldSeed(expandedInitialWorld, consumer, files);
  const slug = posix.basename(consumer, '.json').split('.')[0];
  const story_path = typeof json.story_path === 'string' ? json.story_path : 'user_stories/' + slug + '.md';
  const criteria = Array.isArray(json.criteria) ? json.criteria : storyCriteria(readFileText(files, story_path));
  const criterionByName = new Map();
  for (const item of criteria) {
    const named = /^\*\*([a-z0-9]+(?:-[a-z0-9]+)*)\*\*\s+/.exec(item?.text ?? '');
    if (named && typeof item?.id === 'string') criterionByName.set(named[1], item.id);
  }
  const resolveCriterionId = key => {
    const raw = String(key);
    if (/^\d+$/.test(raw)) return 'AC' + raw;
    if (criterionByName.has(raw)) return criterionByName.get(raw);
    return raw;
  };
  const defaultEntryPath = typeof json.entry_path === 'string' && json.entry_path.trim() ? json.entry_path
    : Array.isArray(json.entry_paths) && json.entry_paths.length === 1 && typeof json.entry_paths[0] === 'string'
      ? json.entry_paths[0] : undefined;

  const expandCheckValue = (value, section) => {
    const expanded = macros.expandValue(value, section, []);
    if (hasStepResultRef(expanded)) {
      throw scenarioError('invalid-step-ref', section, '"$step" resolves only in step "input", not in "checks".');
    }
    return expanded;
  };
  const expandTupleCheck = (criterion_id, tuple, section) => {
    const expanded = expandCheckValue(tuple, section);
    if (expanded[0] === 'error' && expanded.length === 3) {
      return { criterion_id, target: 'error', path: '/code', op: OPERATORS[expanded[1]] ?? expanded[1], value: expanded[2] };
    }
    return { criterion_id, target: expanded[0], path: expanded[1], op: OPERATORS[expanded[2]] ?? expanded[2], value: expanded[3] };
  };

  const steps = json.steps.map((step, index) => {
    const section = `steps[${index}]`;
    if (!plainObject(step)) throw scenarioError('invalid-step', section, 'A step must be a JSON object.');
    const unknownKeys = Object.keys(step).filter(key => !ALLOWED_STEP_KEYS.has(key));
    if (unknownKeys.length) {
      throw scenarioError('invalid-step', section, `Step has unknown keys: ${unknownKeys.map(key => `"${key}"`).join(', ')}.`);
    }
    if (Object.hasOwn(step, 'step_id') && Object.hasOwn(step, 'id') && step.step_id !== step.id) {
      throw scenarioError('invalid-step', section, 'Step specifies conflicting "step_id" and "id".');
    }
    if (Object.hasOwn(step, 'operation') && Object.hasOwn(step, 'op') && step.operation !== step.op) {
      throw scenarioError('invalid-step', section, 'Step specifies conflicting "operation" and "op".');
    }
    const normExpectedErr = Object.hasOwn(step, 'expected_error') ? normalizeErrorSpec(step.expected_error) : undefined;
    const normErr = Object.hasOwn(step, 'error') ? normalizeErrorSpec(step.error) : undefined;
    if (Object.hasOwn(step, 'expected_error') && Object.hasOwn(step, 'error')
        && stringifyJson(normExpectedErr) !== stringifyJson(normErr)) {
      throw scenarioError('invalid-step', section, 'Step specifies conflicting "expected_error" and "error".');
    }
    if (Object.hasOwn(step, 'from') && Object.hasOwn(step, 'input')) {
      throw scenarioError('invalid-step', section, 'Step cannot specify both "from" and "input"; put "patch" alongside "from".');
    }

    const step_id = step.step_id ?? step.id ?? 'step-' + (index + 1);
    const entry_path = step.entry_path ?? defaultEntryPath;
    const operation = step.operation ?? step.op;

    let stepInput;
    if (Object.hasOwn(step, 'from')) {
      stepInput = macros.resolveBaseRef(step.from, [], `${section}.from`);
    } else if (Object.hasOwn(step, 'input')) {
      stepInput = macros.expandValue(step.input, `${section}.input`, []);
    } else {
      stepInput = {};
    }
    if (Object.hasOwn(step, 'patch')) {
      const expandedPatch = macros.expandValue(step.patch, `${section}.patch`, []);
      stepInput = mergePatch(stepInput, expandedPatch);
    }
    if (Object.hasOwn(step, 'set')) {
      const expandedSet = macros.expandValue(step.set, `${section}.set`, []);
      stepInput = applyPointerSet(stepInput, expandedSet, `${section}.set`);
    }
    macros.recordStepInput(step_id, stepInput);

    let checks = step.checks ?? [];
    if (Array.isArray(checks)) {
      checks = checks.map((check, cIdx) => {
        const checkSection = `${section}.checks[${cIdx}]`;
        if (Array.isArray(check)) {
          return expandTupleCheck(resolveCriterionId(check[0]), check.slice(1), checkSection);
        }
        const expanded = expandCheckValue(check, checkSection);
        if (plainObject(expanded) && typeof expanded.op === 'string' && Object.hasOwn(OPERATORS, expanded.op)) {
          return { ...expanded, op: OPERATORS[expanded.op] };
        }
        return expanded;
      });
    } else if (plainObject(checks)) {
      checks = Object.entries(checks).flatMap(([number, list]) => {
        const criterion_id = resolveCriterionId(number);
        if (!Array.isArray(list)) return [];
        const items = typeof list[0] === 'string' ? [list] : list;
        return items.map((check, cIdx) => {
          const checkSection = `${section}.checks[${JSON.stringify(number)}][${cIdx}]`;
          if (Array.isArray(check)) return expandTupleCheck(criterion_id, check, checkSection);
          const expanded = expandCheckValue(check, checkSection);
          if (plainObject(expanded)) {
            const op = typeof expanded.op === 'string' ? (OPERATORS[expanded.op] ?? expanded.op) : expanded.op;
            return { criterion_id, ...expanded, ...(op !== undefined ? { op } : {}) };
          }
          return { criterion_id, ...expanded };
        });
      });
    }

    const outStep = { step_id, entry_path, operation, input: stepInput, checks };
    const resolvedError = normExpectedErr ?? normErr;
    if (resolvedError !== undefined) outStep.expected_error = resolvedError;
    if (Object.hasOwn(step, 'simulation_overrides')) {
      outStep.simulation_overrides = macros.expandValue(step.simulation_overrides, `${section}.simulation_overrides`, []);
    }
    if (Object.hasOwn(step, 'model')) outStep.model = step.model;
    return outStep;
  });

  const result = {
    schema_version: 'prompt-runtime.program-scenario.v1',
    story_path,
    criteria,
    initial_world,
    context: Array.isArray(json.context) ? json.context : [],
    steps,
  };
  for (const key of ['entry_paths', 'simulation', '$simulation', 'check_exemptions', 'context_byte_budget', 'criteria_scope', 'prompt_mappings', 'app_maps']) {
    if (Object.hasOwn(json, key)) result[key] = json[key];
  }
  return result;
}

const isWhole = path => path === '' || path === '/';
const hasReference = value => Array.isArray(value) ? value.some(hasReference)
  : plainObject(value) && Object.entries(value).some(([key, item]) => key.startsWith('$') || hasReference(item));

// Story steps keyed by [entry_path, operation], each with its scenario's initial world and whether it is first.
function scenarioSteps(files) {
  const steps = new Map();
  const declined = new Map();
  const recordDeclined = (key, entry) => {
    if (!declined.has(key)) declined.set(key, []);
    declined.get(key).push(entry);
  };
  const paths = [...files.keys()].filter(isScenarioPath).sort();
  for (const path of paths) {
    let raw;
    try { raw = parseJson(files.get(path).toString('utf8')); } catch { continue; }
    let scenario = null;
    try { scenario = expandScenario(raw, path, files); }
    catch (error) {
      if (plainObject(raw) && Array.isArray(raw.steps)) {
        const fallbackEntry = typeof raw.entry_path === 'string' ? raw.entry_path
          : Array.isArray(raw.entry_paths) && raw.entry_paths.length === 1 && typeof raw.entry_paths[0] === 'string'
            ? raw.entry_paths[0] : undefined;
        raw.steps.forEach((step, index) => {
          if (!plainObject(step)) return;
          const entryPath = typeof step.entry_path === 'string' ? step.entry_path : fallbackEntry;
          const operation = typeof step.operation === 'string' ? step.operation : step.op;
          if (typeof entryPath !== 'string' || typeof operation !== 'string') return;
          recordDeclined(JSON.stringify([entryPath, operation]), {
            path,
            step_id: step.step_id ?? step.id ?? 'step-' + (index + 1),
            code: error.code ?? 'unsupported-scenario',
            reason: error.message,
          });
        });
      }
      continue;
    }
    if (!scenario) continue;
    const initial = plainObject(scenario.initial_world) ? scenario.initial_world : {};
    scenario.steps.forEach((step, index) => {
      if (!plainObject(step) || typeof step.entry_path !== 'string' || typeof step.operation !== 'string') return;
      const key = JSON.stringify([step.entry_path, step.operation]);
      if (!steps.has(key)) steps.set(key, []);
      steps.get(key).push({ path, step, first: index === 0, initial });
    });
  }
  return { steps, declined };
}

// One vector from one Story step, only when its checks fix the whole outcome. Otherwise null + optional reason.
function deriveStepVector({ path, step, first, initial }, { readFields, writes, records, bound }) {
  const reads = readFields.length > 0;
  if (!plainObject(step.input)) {
    return {
      vector: null,
      decline: { path, step_id: step.step_id, code: 'non-object-input', reason: 'Step input is not a JSON object.' },
    };
  }
  if (hasReference(step.input)) {
    return {
      vector: null,
      decline: {
        path,
        step_id: step.step_id,
        code: 'unresolved-input-reference',
        reason: 'Step input contains an unresolved "$" reference that cannot be preserved as a static validation vector.',
      },
    };
  }
  if (!Array.isArray(step.checks) || !step.checks.length) return { vector: null, decline: null };
  if ((reads || writes) && (!first || hasReference(initial))) return { vector: null, decline: null };
  const vector = { input: step.input };
  for (const check of step.checks) {
    if (!plainObject(check) || check.op !== 'equals') return { vector: null, decline: null };
    if (check.target === 'result' && isWhole(check.path)) vector.expected = check.value;
    else if (check.target === 'error' && check.path === '/code' && typeof check.value === 'string') {
      vector.expected_error = { ...(plainObject(vector.expected_error) ? vector.expected_error : {}), code: check.value };
    } else if (check.target === 'error' && isWhole(check.path) && plainObject(check.value)) {
      vector.expected_error = { ...check.value, ...(plainObject(vector.expected_error) ? vector.expected_error : {}) };
    } else if (check.target === 'world' && isWhole(check.path) && plainObject(check.value)) vector.expected_world = check.value;
    else return { vector: null, decline: null };
  }
  if (Object.hasOwn(vector, 'expected') === Object.hasOwn(vector, 'expected_error')) return { vector: null, decline: null };
  if (writes && !Object.hasOwn(vector, 'expected_world')) return { vector: null, decline: null };
  const unrepresented = reason => ({ vector: null, decline: { path, step_id: step.step_id, code: 'starting-state-unrepresented', reason } });
  const record = records.get(path);
  if (record) {
    // The record restores the case's starting resources; a vector is one call from that state.
    const resources = Array.isArray(record.resources) ? record.resources : [];
    if (resources.length && !first) {
      return unrepresented(`Step ${step.step_id} runs after earlier steps that change its resources, and only the case's starting resources are recorded.`);
    }
    const missing = resources.find(resource => !plainObject(resource) || !plainObject(resource.tables));
    if (missing) return unrepresented(`Resource ${missing?.resource} (${missing?.mode}) has no recorded rows, so a vector cannot restore its starting state.`);
    const local = (Array.isArray(record.steps) ? record.steps : []).find(item => plainObject(item) && item.step_id === step.step_id);
    if (plainObject(local?.dependencies)) vector.dependencies = local.dependencies;
    if (Array.isArray(local?.effects)) vector.effects = local.effects;
    if (Array.isArray(local?.trace)) vector.trace = local.trace;
    if (resources.length) {
      vector.resources = resources;
      if (Array.isArray(record.final_resources) && record.steps.length === 1) vector.final_resources = record.final_resources;
    }
  } else if (Object.keys(bound?.declared_resources ?? {}).length) {
    return {
      vector: null,
      decline: {
        path, step_id: step.step_id, code: 'starting-state-missing',
        reason: `It uses ${Object.keys(bound.declared_resources).sort().join(', ')}, but its test has no local comparison record, so its starting state is unknown.`,
      },
    };
  }
  if (reads || writes) {
    vector.world = initial;
    vector.world_fields = [...new Set([...Object.keys(initial), ...readFields])];
  }
  return { vector, decline: null };
}

// The world fields that Story checks and vectors show: initial fields, fields set, and fields removed.
function worldFields(items, set) {
  const reads = new Set(), writes = new Set(), deletes = new Set();
  const compare = (before, after) => {
    for (const field of Object.keys(after)) writes.add(field);
    for (const field of Object.keys(before)) if (!Object.hasOwn(after, field)) deletes.add(field);
  };
  for (const { step, first, initial } of items) {
    for (const field of Object.keys(initial)) reads.add(field);
    for (const check of Array.isArray(step.checks) ? step.checks : []) {
      if (!plainObject(check) || check.target !== 'world') continue;
      if (isWhole(check.path)) {
        if (plainObject(check.value)) compare(first ? initial : {}, check.value);
      } else if (typeof check.path === 'string') {
        const field = check.path.split('/')[1];
        if (field) writes.add(field.replaceAll('~1', '/').replaceAll('~0', '~'));
      }
    }
  }
  for (const vector of set?.vectors ?? []) {
    const world = plainObject(vector.world) ? vector.world : {};
    for (const field of [...Object.keys(world), ...(Array.isArray(vector.world_fields) ? vector.world_fields : [])]) {
      if (typeof field === 'string') reads.add(field);
    }
    if (plainObject(vector.expected_world)) compare(world, vector.expected_world);
  }
  for (const field of [...writes, ...deletes]) reads.add(field);
  return { readFields: [...reads].sort(), writeFields: [...writes].sort(), deleteFields: [...deletes].sort() };
}

// Rows for the Runtime Client's config.operations({ source_digest, sources }) port: one row for each
// (prompt, operation) that a Story scenario step or a vector file names. With `hybrid` bindings from
// hybrid-host.mjs, a migrated operation also carries its dependencies, interfaces and resources.
export function discoverOperations({ sources, hybrid, comparisons = [] }) {
  const isRecord = path => path.startsWith(LOCAL_COMPARISON_ROOT + '/');
  const files = new Map(sources.filter(({ path }) => !isRecord(path)).map(({ path, bytes }) => [path, Buffer.from(bytes)]));
  const records = localComparisons([...sources, ...comparisons].filter(({ path }) => isRecord(path)));
  const vectors = vectorSets(files);
  const { steps: stories, declined } = scenarioSteps(files);
  const keys = new Set([...stories.keys(), ...declined.keys(), ...vectors.keys()]);
  const rows = [];
  for (const key of keys) {
    const [path, operation] = JSON.parse(key);
    if (!path.startsWith('prompts/') || !path.endsWith('.prompt.md') || !files.has(path) || !operation.trim()) continue;
    const items = stories.get(key) ?? [];
    const declinedVectors = [...(declined.get(key) ?? [])];
    const set = vectors.get(key);
    const { readFields, writeFields, deleteFields } = worldFields(items, set);
    const writes = writeFields.length > 0 || deleteFields.length > 0;
    let approved = set?.vectors ?? [];
    let vector_source = approved.length ? 'vectors' : null;
    // No explicit vectors: derive them from the Story steps whose checks fix the whole outcome.
    if (!approved.length) {
      const seen = new Set();
      const derived = [];
      const bound = hybridFor(hybrid, path, operation);
      for (const item of items) {
        const { vector, decline } = deriveStepVector(item, { readFields, writes, records, bound });
        if (decline) {
          declinedVectors.push(decline);
          continue;
        }
        if (vector) derived.push({ vector, item });
      }
      // The same call from the same starting state with two outcomes cannot both be right: such
      // vectors are declined, never kept as ambiguous evidence.
      const outcomes = new Map();
      for (const { vector } of derived) {
        const start = stringifyJson([vector.input, vector.world ?? null, vector.resources ?? null]);
        if (!outcomes.has(start)) outcomes.set(start, new Set());
        outcomes.get(start).add(stringifyJson([vector.expected, vector.expected_error, vector.expected_world]));
      }
      approved = [];
      for (const { vector, item } of derived) {
        // Only for operations being migrated. In any other project, vectors that disagree must stay, so no single program can pass them all.
        const migrating = bound || records.has(item.path);
        if (migrating && outcomes.get(stringifyJson([vector.input, vector.world ?? null, vector.resources ?? null])).size > 1) {
          declinedVectors.push({ path: item.path, step_id: item.step.step_id, code: 'ambiguous-starting-state',
            reason: 'Another test gives the same input a different outcome, and no recorded starting state tells them apart.' });
          continue;
        }
        const id = stringifyJson(vector);
        if (!seen.has(id) && seen.add(id)) approved.push(vector);
      }
      vector_source = approved.length ? 'stories' : null;
    }
    const inputs = [...items.map(item => item.step.input), ...approved.map(vector => vector.input)];
    const objectInput = inputs.length > 0 && inputs.every(plainObject);
    const codes = Array.isArray(set?.errors) ? set.errors.filter(code => typeof code === 'string') : null;
    const bound = hybridFor(hybrid, path, operation);
    const baseProfile = set?.profile ?? ['value', ...(readFields.length ? ['world-read'] : []), ...(writes ? ['world-write'] : [])];
    rows.push({
      path, operation, files: closure(path, files),
      called_interfaces: bound?.called_interfaces ?? {}, declared_resources: bound?.declared_resources ?? {},
      declaration: {
        validateInput: value => (objectInput ? plainObject(value) : true) && jsonValue(value),
        validateResult: value => jsonValue(value),
        validateError: error => plainObject(error) && typeof error.code === 'string' && error.code.length > 0 &&
          (!codes || codes.includes(error.code)) && jsonValue(error),
        bindings: bound?.bindings ?? {}, dependencies: bound?.dependencies ?? {}, readFields,
        writeFields: Object.fromEntries(writeFields.map(field => [field, value => jsonValue(value)])),
        deleteFields, clock: false, randomness: false, domainErrorWrites: false,
      },
      vectors: approved,
      vector_source,
      ...(declinedVectors.length ? { declined_vectors: declinedVectors } : {}),
      profile: bound ? hybridProfile(baseProfile, bound) : baseProfile,
      ...(bound ? { evidence_key: bound.evidence_key, ...(bound.blocked ? { blocked: bound.blocked } : {}) } : {}),
    });
  }
  return rows.sort((a, b) => (a.path + '#' + a.operation > b.path + '#' + b.operation) -
    (a.path + '#' + a.operation < b.path + '#' + b.operation));
}

// Local comparison records keyed by the test path they belong to. A record whose path, schema or
// test_path does not match is ignored.
function localComparisons(list) {
  const records = new Map();
  for (const { path, bytes } of list) {
    let value;
    try { value = parseJson(Buffer.from(bytes).toString('utf8')); } catch { continue; }
    const testPath = path.slice(LOCAL_COMPARISON_ROOT.length + 1);
    if (plainObject(value) && value.schema === LOCAL_COMPARISON_SCHEMA && value.test_path === testPath && Array.isArray(value.steps)) {
      records.set(testPath, value);
    }
  }
  return records;
}

function hybridFor(hybrid, path, operation) {
  return Array.isArray(hybrid?.operations)
    ? hybrid.operations.find(item => item.path === path && item.operation === operation) ?? null : null;
}

// Nested calls need `nested-call`; a bound resource needs the profile of its mode.
function hybridProfile(profile, bound) {
  const out = new Set(profile);
  if (Object.keys(bound.dependencies ?? {}).length) out.add('nested-call');
  for (const meta of Object.values(bound.declared_resources ?? {})) {
    if (meta.mode === 'remote') out.add(meta.grants.includes('write') ? 'live-write' : 'live-read');
    else out.add('simulated-resource');
  }
  return [...out];
}

export function createOperationsPort({ hybrid } = {}) {
  return async ({ sources }) => discoverOperations({ sources, hybrid });
}
