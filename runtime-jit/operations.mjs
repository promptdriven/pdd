// Prompt: prompts/cli/client-jit-host.prompt.md

import { createHash } from 'node:crypto';
import { lstatSync, readdirSync, readFileSync } from 'node:fs';
import { join, posix } from 'node:path';
import { parseJson } from './module-host.mjs';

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

function fieldValidators(schemas) {
  return Object.fromEntries(Object.entries(plainObject(schemas) ? schemas : {}).map(([field, schema]) =>
    [field, compileSchema(schema)]));
}

// Rows for the Runtime Client's config.operations({ source_digest, sources }) port.
export function discoverOperations({ sources }) {
  const files = new Map(sources.map(({ path, bytes }) => [path, Buffer.from(bytes)]));
  const vectors = vectorSets(files);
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
      const set = vectors.get(JSON.stringify([path, entry.operation]));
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
        vectors: set?.vectors ?? [],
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
