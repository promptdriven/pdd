// Prompt: prompts/cli/client-jit-host.prompt.md

import { createHash } from 'node:crypto';
import { lstatSync, readdirSync, readFileSync } from 'node:fs';
import { join, posix } from 'node:path';
import { parseJson, stringifyJson } from './module-host.mjs';
import { isExcludedPromptSvgPath } from './runtime-runner.mjs';
import {
  allowsUploadPath,
  checkRegularNoSymlink,
  loadPhysicalWorkspaceAllowedPaths,
  loadRuntimeUploadPolicy,
} from './runtime-scope.mjs';

export const VECTOR_DIRS = Object.freeze(['test/client-jit', 'tests/client-jit']);
const SCENARIO_DIRS = ['test/runtime', 'tests/runtime', 'tests'];
const CASE_PATH = /(?:^|\/)(?:test|tests|user_stories)\//;
const FILE_BYTES = 1024 * 1024;
const CONTRACT_CAP_BYTES = 64 * 1024;
const CAPTURE_BYTES = 32 * 1024 * 1024;
const plainObject = value => value !== null && typeof value === 'object' &&
  [null, Object.prototype].includes(Object.getPrototypeOf(value));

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
  const list = [...sources].map(([path, bytes]) => ({ path, bytes }));
  return { sha256: captureDigest(list), sources: list, stories: scenarioStories(list) };
}

function scenarioStories(sources) {
  const stories = new Map();
  for (const { path, bytes } of sources) {
    if (!path.endsWith('.json') || VECTOR_DIRS.some(dir => path.startsWith(dir + '/'))) continue;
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
const OPERATORS = { '=': 'equals', '!=': 'not_equals', '>=': 'at_least', '<=': 'at_most', '<': 'lt', '>': 'gt' };

function storyCriteria(text) {
  const section = /^## Acceptance criteria[ \t]*$([\s\S]*?)(?=^## |(?![\s\S]))/m.exec(text ?? '');
  return section ? [...section[1].matchAll(/^\d+\.\s+(.+)$/gm)].map((match, index) => ({ id: 'AC' + (index + 1), text: match[1].trim() })) : [];
}

export function expandScenario(json, path, files) {
  if (!json || !Array.isArray(json.steps)) return null;
  if (json.schema_version === 'prompt-runtime.program-scenario.v1' && Array.isArray(json.criteria)) return json;
  const slug = posix.basename(path, '.json').split('.')[0];
  const story_path = typeof json.story_path === 'string' ? json.story_path : 'user_stories/' + slug + '.md';
  const criteria = Array.isArray(json.criteria) ? json.criteria : storyCriteria(files.get(story_path)?.toString('utf8'));
  const earlier = new Map();
  const steps = json.steps.map((step, index) => {
    const step_id = step.step_id ?? step.id ?? 'step-' + (index + 1);
    let input;
    let unresolved = null;
    try { input = stepInput(step, json.seeds, earlier); } catch (error) {
      if (!(error instanceof Unresolved)) throw error;
      unresolved = error.message;
    }
    if (!unresolved) earlier.set(step_id, input);
    let checks = step.checks ?? [];
    if (!Array.isArray(checks)) {
      checks = Object.entries(checks).flatMap(([number, list]) => (Array.isArray(list) ? list : []).map(check => {
        const criterion_id = /^\d+$/.test(number) ? 'AC' + number : number;
        if (!Array.isArray(check)) return { criterion_id, ...check };
        if (check[0] === 'error' && check.length === 3) {
          return { criterion_id, target: 'error', path: '/code', op: OPERATORS[check[1]] ?? check[1], value: check[2] };
        }
        return { criterion_id, target: check[0], path: check[1], op: OPERATORS[check[2]] ?? check[2], value: check[3] };
      }));
    }
    return {
      step_id, entry_path: step.entry_path ?? json.entry_path, operation: step.operation ?? step.op,
      ...(unresolved ? { unresolved } : { input }), checks,
    };
  });
  return {
    schema_version: 'prompt-runtime.program-scenario.v1', story_path, criteria,
    initial_world: json.initial_world ?? {}, context: [], steps,
  };
}

// A compact step's input, built in the compact compiler's order (#4274): the base named by `from`
// (a seed, `step:<id>` or an earlier step's id) or the direct `input`, then the merge `patch`, then
// the pointer `set`. A form this reader does not resolve throws Unresolved with the reason.
class Unresolved extends Error {}
const MACROS = ['$use', '$from', '$json', '$step', '$seed', '$ref'];
const hasMacro = value => Array.isArray(value) ? value.some(hasMacro)
  : plainObject(value) && Object.entries(value).some(([key, item]) => MACROS.includes(key) || hasMacro(item));

function stepInput(step, seeds, earlier) {
  const patch = Object.hasOwn(step, 'patch');
  const set = Object.hasOwn(step, 'set');
  let input;
  if (Object.hasOwn(step, 'from')) input = baseInput(step.from, seeds, earlier);
  else if (!patch && !set) return step.input ?? {};
  else input = structuredClone(step.input ?? {});
  if (patch) {
    if (hasMacro(step.patch)) throw new Unresolved('"patch" uses a macro this reader does not resolve.');
    input = mergePatch(input, step.patch);
  }
  if (set) {
    if (hasMacro(step.set)) throw new Unresolved('"set" uses a macro this reader does not resolve.');
    input = setPointers(input, step.set);
  }
  return input;
}

function baseInput(ref, seeds, earlier) {
  if (typeof ref !== 'string' || !ref.trim()) throw new Unresolved('"from" must name a seed or an earlier step.');
  if (ref.startsWith('step:')) {
    const id = ref.slice(5);
    if (!earlier.has(id)) throw new Unresolved(`Unknown earlier step "${id}" in "${ref}".`);
    return structuredClone(earlier.get(id));
  }
  if (ref.startsWith('$seed.')) throw new Unresolved(`"${ref}" is a file seed, which this reader does not resolve.`);
  if (seeds !== undefined && !plainObject(seeds)) throw new Unresolved('Top-level "seeds" must be a JSON object.');
  if (seeds && Object.hasOwn(seeds, ref)) {
    if (hasMacro(seeds[ref])) throw new Unresolved(`Seed "${ref}" uses a macro this reader does not resolve.`);
    return structuredClone(seeds[ref]);
  }
  if (earlier.has(ref)) return structuredClone(earlier.get(ref));
  throw new Unresolved(`Unknown seed or earlier step "${ref}".`);
}

// Own data properties only, so a "__proto__" key stays a plain key.
function put(object, key, value) {
  Object.defineProperty(object, key, { value, enumerable: true, writable: true, configurable: true });
}

// JSON Merge Patch (RFC 7386): null removes a key, an object merges, anything else replaces.
function mergePatch(target, patch) {
  if (!plainObject(patch)) return structuredClone(patch);
  const out = plainObject(target) ? target : {};
  for (const [key, value] of Object.entries(patch)) {
    if (value === null) delete out[key];
    else put(out, key, mergePatch(Object.hasOwn(out, key) ? out[key] : {}, value));
  }
  return out;
}

function pointerTokens(pointer) {
  if (pointer === '') return [];
  if (!pointer.startsWith('/')) throw new Unresolved(`Invalid JSON Pointer "${pointer}"; pointers must be "" or start with "/".`);
  return pointer.slice(1).split('/').map(part => {
    if (/~(?![01])/.test(part)) throw new Unresolved(`Invalid JSON Pointer "${pointer}"; "~" must be followed by 0 or 1.`);
    return part.replace(/~1/g, '/').replace(/~0/g, '~');
  });
}

const arrayIndex = token => (/^\d+$/.test(token) ? Number(token) : -1);

// Pointer assignments in order. Missing object members are created; arrays grow only at their end.
function setPointers(base, set) {
  if (!plainObject(set)) throw new Unresolved('"set" overrides must be a JSON object mapping JSON Pointers to values.');
  let root = base;
  for (const [pointer, raw] of Object.entries(set)) {
    const value = structuredClone(raw);
    const tokens = pointerTokens(pointer);
    if (!tokens.length) { root = value; continue; }
    let holder = root;
    for (const token of tokens.slice(0, -1)) {
      if (Array.isArray(holder)) {
        const index = arrayIndex(token);
        if (index < 0 || index >= holder.length) throw new Unresolved(`JSON Pointer "${pointer}" index "${token}" is out of bounds.`);
        holder = holder[index];
      } else if (plainObject(holder)) {
        if (!Object.hasOwn(holder, token) || (holder[token] === null || typeof holder[token] !== 'object')) put(holder, token, {});
        holder = holder[token];
      } else throw new Unresolved(`JSON Pointer "${pointer}" cannot traverse scalar at "${token}".`);
    }
    const last = tokens.at(-1);
    if (Array.isArray(holder)) {
      const index = last === '-' ? holder.length : arrayIndex(last);
      if (index < 0 || index > holder.length) throw new Unresolved(`JSON Pointer "${pointer}" array index "${last}" is out of bounds.`);
      holder[index] = value;
    } else if (plainObject(holder)) put(holder, last, value);
    else throw new Unresolved(`JSON Pointer "${pointer}" target parent is not an object or array.`);
  }
  return root;
}

const isWhole = path => path === '' || path === '/';
const hasReference = value => Array.isArray(value) ? value.some(hasReference)
  : plainObject(value) && Object.entries(value).some(([key, item]) => key.startsWith('$') || hasReference(item));

// Story steps keyed by [entry_path, operation], each with its scenario's initial world and whether it is first.
function scenarioSteps(files) {
  const steps = new Map();
  const paths = [...files.keys()].filter(path => path.endsWith('.json') &&
    SCENARIO_DIRS.some(dir => path.startsWith(dir + '/')) && !VECTOR_DIRS.some(dir => path.startsWith(dir + '/'))).sort();
  for (const path of paths) {
    let scenario = null;
    try { scenario = expandScenario(parseJson(files.get(path).toString('utf8')), path, files); } catch { continue; }
    if (!scenario) continue;
    const initial = plainObject(scenario.initial_world) ? scenario.initial_world : {};
    scenario.steps.forEach((step, index) => {
      if (!plainObject(step) || typeof step.entry_path !== 'string' || typeof step.operation !== 'string') return;
      const key = JSON.stringify([step.entry_path, step.operation]);
      if (!steps.has(key)) steps.set(key, []);
      steps.get(key).push({ step, first: index === 0, initial });
    });
  }
  return steps;
}

// One vector from one Story step, only when its checks fix the whole outcome. Otherwise null.
function stepVector({ step, first, initial }, { readFields, writes }) {
  const reads = readFields.length > 0;
  if (!plainObject(step.input) || hasReference(step.input) || !Array.isArray(step.checks) || !step.checks.length) return null;
  if ((reads || writes) && !first) return null;
  const vector = { input: step.input };
  for (const check of step.checks) {
    if (!plainObject(check) || check.op !== 'equals') return null;
    if (check.target === 'result' && isWhole(check.path)) vector.expected = check.value;
    else if (check.target === 'error' && check.path === '/code' && typeof check.value === 'string') {
      vector.expected_error = { ...(plainObject(vector.expected_error) ? vector.expected_error : {}), code: check.value };
    } else if (check.target === 'error' && isWhole(check.path) && plainObject(check.value)) {
      vector.expected_error = { ...check.value, ...(plainObject(vector.expected_error) ? vector.expected_error : {}) };
    } else if (check.target === 'world' && isWhole(check.path) && plainObject(check.value)) vector.expected_world = check.value;
    else return null;
  }
  if (Object.hasOwn(vector, 'expected') === Object.hasOwn(vector, 'expected_error')) return null;
  if (writes && !Object.hasOwn(vector, 'expected_world')) return null;
  if (reads || writes) {
    vector.world = initial;
    vector.world_fields = [...new Set([...Object.keys(initial), ...readFields])];
  }
  return vector;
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
// (prompt, operation) that a Story scenario step or a vector file names.
export function discoverOperations({ sources }) {
  const files = new Map(sources.map(({ path, bytes }) => [path, Buffer.from(bytes)]));
  const vectors = vectorSets(files);
  const stories = scenarioSteps(files);
  const keys = new Set([...stories.keys(), ...vectors.keys()]);
  const rows = [];
  for (const key of keys) {
    const [path, operation] = JSON.parse(key);
    if (!path.startsWith('prompts/') || !path.endsWith('.prompt.md') || !files.has(path) || !operation.trim()) continue;
    const items = stories.get(key) ?? [];
    const set = vectors.get(key);
    const { readFields, writeFields, deleteFields } = worldFields(items, set);
    const writes = writeFields.length > 0 || deleteFields.length > 0;
    let approved = set?.vectors ?? [];
    let vector_source = approved.length ? 'vectors' : null;
    // No explicit vectors: derive them from the Story steps whose checks fix the whole outcome.
    if (!approved.length) {
      const seen = new Set();
      approved = items.map(item => stepVector(item, { readFields, writes })).filter(vector => {
        const id = vector && stringifyJson(vector);
        return id && !seen.has(id) && seen.add(id);
      });
      vector_source = approved.length ? 'stories' : null;
    }
    const inputs = [...items.filter(item => !item.step.unresolved).map(item => item.step.input), ...approved.map(vector => vector.input)];
    const objectInput = inputs.length > 0 && inputs.every(plainObject);
    const codes = Array.isArray(set?.errors) ? set.errors.filter(code => typeof code === 'string') : null;
    rows.push({
      path, operation, files: closure(path, files), called_interfaces: {}, declared_resources: {},
      declaration: {
        validateInput: value => (objectInput ? plainObject(value) : true) && jsonValue(value),
        validateResult: value => jsonValue(value),
        validateError: error => plainObject(error) && typeof error.code === 'string' && error.code.length > 0 &&
          (!codes || codes.includes(error.code)) && jsonValue(error),
        bindings: {}, dependencies: {}, readFields,
        writeFields: Object.fromEntries(writeFields.map(field => [field, value => jsonValue(value)])),
        deleteFields, clock: false, randomness: false, domainErrorWrites: false,
      },
      vectors: approved,
      vector_source,
      profile: set?.profile ?? ['value', ...(readFields.length ? ['world-read'] : []), ...(writes ? ['world-write'] : [])],
    });
  }
  return rows.sort((a, b) => (a.path + '#' + a.operation > b.path + '#' + b.operation) -
    (a.path + '#' + a.operation < b.path + '#' + b.operation));
}

export function createOperationsPort() {
  return async ({ sources }) => discoverOperations({ sources });
}
