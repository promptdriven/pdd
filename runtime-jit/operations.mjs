// Prompt: prompts/cli/client-jit-host.prompt.md

import { createHash } from 'node:crypto';
import { lstatSync, readdirSync, readFileSync } from 'node:fs';
import { join, posix } from 'node:path';
import { parseJson, stringifyJson } from './module-host.mjs';

export const VECTOR_DIRS = Object.freeze(['test/client-jit', 'tests/client-jit']);
const SCENARIO_DIRS = ['test/runtime', 'tests/runtime', 'tests'];
const CASE_PATH = /(?:^|\/)(?:test|tests|user_stories)\//;
const FILE_BYTES = 1024 * 1024;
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

function walk(root, dir, out, accept, depth = 0) {
  if (depth > 12) return;
  let entries;
  try { entries = readdirSync(join(root, dir), { withFileTypes: true }); }
  catch { return; }
  for (const entry of entries.sort((a, b) => (a.name > b.name) - (a.name < b.name))) {
    if (entry.name.startsWith('.') || entry.name === 'node_modules' || entry.name === 'target') continue;
    const path = dir ? dir + '/' + entry.name : entry.name;
    if (entry.isDirectory()) walk(root, path, out, accept, depth + 1);
    else if (entry.isFile() && accept(path)) out.add(path);
  }
}

function readSource(root, path) {
  try {
    const stat = lstatSync(join(root, path));
    if (!stat.isFile() || stat.size > FILE_BYTES) return null;
    return readFileSync(join(root, path));
  } catch {
    return null;
  }
}

// Read prompts, their linked contracts, Stories, scenarios and approved vectors from a PDD repo.
export function captureRepository(root) {
  const paths = new Set();
  walk(root, 'prompts', paths, path => path.endsWith('.prompt.md'));
  walk(root, 'user_stories', paths, path => path.endsWith('.md'));
  for (const dir of [...VECTOR_DIRS, ...SCENARIO_DIRS]) walk(root, dir, paths, path => path.endsWith('.json'));
  const sources = new Map();
  let total = 0;
  const add = path => {
    if (sources.has(path)) return;
    const bytes = readSource(root, path);
    if (!bytes || (total += bytes.byteLength) > CAPTURE_BYTES) return;
    sources.set(path, bytes);
  };
  for (const path of paths) add(path);
  const pending = [...sources.keys()].filter(path => path.endsWith('.md'));
  while (pending.length) {
    const path = pending.pop();
    for (const edge of dependencyLinks(path, sources.get(path).toString('utf8'))) {
      if (!sources.has(edge.path) && !CASE_PATH.test(edge.path)) {
        add(edge.path);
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

export function parseInterface(text) {
  const match = /<details><summary>Runtime interface<\/summary>\s*```json\s*\n([\s\S]*?)\n```/.exec(text);
  if (!match) return null;
  try {
    const value = parseJson(match[1]);
    return plainObject(value) && Array.isArray(value.entries) ? value : null;
  } catch {
    return null;
  }
}

export function dependencyLinks(path, text) {
  const section = /^## Dependencies[ \t]*$([\s\S]*?)(?=^## |(?![\s\S]))/m.exec(text);
  if (!section) return [];
  const edges = new Map();
  for (const [, label, href] of section[1].matchAll(/\[([^\]]+)\]\(([^)\s]+)\)/g)) {
    if (/^[a-z]+:/i.test(href) || href.startsWith('#')) continue;
    let decoded;
    try { decoded = decodeURI(href.split('#')[0]); } catch { continue; }
    const target = posix.normalize(posix.join(posix.dirname(path), decoded));
    if (!target || target.startsWith('..') || target.startsWith('/')) continue;
    if ([...edges.values()].some(edge => edge.path === target)) continue;
    const base = label.trim() || target;
    const name = edges.has(base) ? base + ' (' + target + ')' : base;
    edges.set(name, { name, path: target });
  }
  return [...edges.values()];
}

// A small JSON Schema subset: the shapes that Runtime interface blocks use.
export function compileSchema(schema) {
  if (schema === undefined || schema === true) return () => true;
  if (!plainObject(schema)) return () => false;
  const integer = value => Number.isInteger(value) || typeof value === 'bigint';
  const types = {
    string: value => typeof value === 'string', integer,
    number: value => typeof value === 'number' || typeof value === 'bigint', boolean: value => typeof value === 'boolean',
    object: plainObject, array: Array.isArray, null: value => value === null,
  };
  const check = (rule, value, depth) => {
    if (depth > 64 || !plainObject(rule)) return rule === true || rule === undefined;
    if (rule.type !== undefined && !(types[rule.type]?.(value) ?? false)) return false;
    if (Array.isArray(rule.enum) && !rule.enum.some(item => JSON.stringify(item) === JSON.stringify(value))) return false;
    if (Object.hasOwn(rule, 'const') && JSON.stringify(rule.const) !== JSON.stringify(value)) return false;
    if (Array.isArray(rule.oneOf) && rule.oneOf.filter(item => check(item, value, depth + 1)).length !== 1) return false;
    if (typeof value === 'string' && ((rule.minLength ?? 0) > value.length || (rule.maxLength ?? Infinity) < value.length)) return false;
    if ((typeof value === 'number' || typeof value === 'bigint') &&
        ((rule.minimum !== undefined && value < rule.minimum) || (rule.maximum !== undefined && value > rule.maximum))) return false;
    if (Array.isArray(value)) {
      if ((rule.minItems ?? 0) > value.length || (rule.maxItems ?? Infinity) < value.length) return false;
      if (rule.items !== undefined && !value.every(item => check(rule.items, item, depth + 1))) return false;
    }
    if (plainObject(value)) {
      const properties = plainObject(rule.properties) ? rule.properties : {};
      if (Array.isArray(rule.required) && !rule.required.every(key => Object.hasOwn(value, key))) return false;
      for (const [key, item] of Object.entries(value)) {
        if (Object.hasOwn(properties, key)) {
          if (!check(properties[key], item, depth + 1)) return false;
        } else if (rule.additionalProperties === false) {
          return false;
        } else if (plainObject(rule.additionalProperties) && !check(rule.additionalProperties, item, depth + 1)) {
          return false;
        }
      }
    }
    return true;
  };
  return value => check(schema, value, 0);
}

function errorCodes(errors) {
  return (Array.isArray(errors) ? errors : []).map(error => typeof error === 'string' ? error : error?.code)
    .filter(code => typeof code === 'string');
}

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
  const steps = json.steps.map((step, index) => {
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
      step_id: step.step_id ?? step.id ?? 'step-' + (index + 1), entry_path: step.entry_path ?? json.entry_path, operation: step.operation ?? step.op,
      input: step.input ?? {}, checks,
    };
  });
  return {
    schema_version: 'prompt-runtime.program-scenario.v1', story_path, criteria,
    initial_world: json.initial_world ?? {}, context: [], steps,
  };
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

function fieldValidators(schemas) {
  return Object.fromEntries(Object.entries(plainObject(schemas) ? schemas : {}).map(([field, schema]) =>
    [field, compileSchema(schema)]));
}

// Rows for the Runtime Client's config.operations({ source_digest, sources }) port.
export function discoverOperations({ sources }) {
  const files = new Map(sources.map(({ path, bytes }) => [path, Buffer.from(bytes)]));
  const vectors = vectorSets(files);
  const stories = scenarioSteps(files);
  const interfaces = new Map();
  for (const [path, bytes] of files) {
    if (!path.endsWith('.prompt.md') || CASE_PATH.test(path)) continue;
    const parsed = parseInterface(bytes.toString('utf8'));
    if (parsed) interfaces.set(path, parsed);
  }
  const rows = [];
  for (const [path, contract] of interfaces) {
    const graph = closure(path, files);
    const calls = (Array.isArray(contract.calls) ? contract.calls : []).map(call => ({
      name: call?.name, path: call?.path ?? call?.prompt_path ?? call?.entry_path, operation: call?.operation,
    })).filter(call => typeof call.path === 'string' && typeof call.operation === 'string');
    const called_interfaces = Object.fromEntries(calls.map(call => [call.path + '#' + call.operation,
      interfaces.get(call.path)?.entries.find(entry => entry?.operation === call.operation) ?? call]));
    const resources = (Array.isArray(contract.resources) ? contract.resources : []).filter(item => typeof item?.name === 'string');
    const declared_resources = Object.fromEntries(resources.map(item => [item.name, item]));
    const bindings = {};
    for (const resource of resources) {
      for (const operation of Array.isArray(resource.operations) ? resource.operations : []) {
        if (typeof operation?.name !== 'string') continue;
        const id = resource.name + '.' + operation.name;
        bindings[id] = { id, revision: '1', access: operation.access ?? resource.access ?? 'read', live: resource.live === true };
      }
    }
    const dependencies = Object.fromEntries(calls.map(call =>
      [call.name ?? call.path + '#' + call.operation, { path: call.path, operation: call.operation }]));
    for (const entry of contract.entries) {
      if (typeof entry?.operation !== 'string') continue;
      const world = plainObject(entry.world) ? entry.world : {};
      const readFields = Array.isArray(world.read) ? world.read.filter(field => typeof field === 'string') : [];
      const writeFields = fieldValidators(world.write);
      const deleteFields = Array.isArray(world.delete) ? world.delete.filter(field => typeof field === 'string') : [];
      const key = JSON.stringify([path, entry.operation]);
      const set = vectors.get(key);
      let approved = set?.vectors ?? [];
      let vector_source = approved.length ? 'vectors' : null;
      // No explicit vectors: derive them from the Story scenarios when a Story fixes every input the step needs.
      if (!approved.length && !calls.length && !Object.keys(bindings).length && entry.clock !== true && entry.randomness !== true) {
        const writes = Object.keys(writeFields).length > 0 || deleteFields.length > 0;
        const seen = new Set();
        approved = (stories.get(key) ?? []).map(item => stepVector(item, { readFields, writes })).filter(vector => {
          const id = vector && stringifyJson(vector);
          return id && !seen.has(id) && seen.add(id);
        });
        vector_source = approved.length ? 'stories' : null;
      }
      const profile = set?.profile ?? [
        'value',
        ...(calls.length ? ['nested-call'] : []),
        ...(Object.keys(bindings).length ? ['simulated-resource'] : []),
        ...(readFields.length ? ['world-read'] : []),
        ...(Object.keys(writeFields).length || deleteFields.length ? ['world-write'] : []),
      ];
      const codes = errorCodes(entry.errors);
      rows.push({
        path, operation: entry.operation, files: graph, called_interfaces, declared_resources,
        declaration: {
          validateInput: compileSchema(entry.input_schema),
          validateResult: compileSchema(entry.result_schema),
          validateError: error => plainObject(error) && codes.includes(error.code),
          bindings, dependencies, readFields, writeFields, deleteFields,
          clock: entry.clock === true, randomness: entry.randomness === true,
          domainErrorWrites: entry.domain_error_writes === true,
        },
        vectors: approved,
        vector_source,
        profile,
      });
    }
  }
  return rows.sort((a, b) => (a.path + '#' + a.operation > b.path + '#' + b.operation) -
    (a.path + '#' + a.operation < b.path + '#' + b.operation));
}

export function createOperationsPort() {
  return async ({ sources }) => discoverOperations({ sources });
}
