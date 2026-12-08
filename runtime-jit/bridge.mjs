#!/usr/bin/env node
// Prompt: prompts/cli/client-jit-host.prompt.md

import { spawnSync } from 'node:child_process';
import { createHash, randomUUID } from 'node:crypto';
import { existsSync, readFileSync, realpathSync } from 'node:fs';
import { createRequire } from 'node:module';
import { basename, dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { defaultStateDir, openArtifactCache } from './cache.mjs';
import { createPddModuleHost, findExecutable, parseJson, PROVIDERS, stringifyJson } from './module-host.mjs';
import { captureRepository, createOperationsPort, expandScenario } from './operations.mjs';

export { expandScenario };

export const BRIDGE_SCHEMA = 'pdd.client-jit.v1';
export const EXIT = Object.freeze({ ok: 0, failed: 1, usage: 2, notProved: 3, internal: 4, unavailable: 5 });
export const POLICY_VERSION = 'pdd-client-jit-host-1';
export const TOOLCHAIN_ID = 'sim-ast-vm-1';
const HERE = dirname(fileURLToPath(import.meta.url));
const MODULES = {
  entrypoints: 'client-jit-entrypoints.mjs', inventory: 'artifact-inventory.mjs', localHost: 'local-module-host.mjs',
  protocol: 'client-jit.mjs', root: 'client-jit-root.mjs',
};
const DAY_MS = 86_400_000;
// Sign-in and server settings never reach a local agent or the sandbox.
const PRIVATE_ENV = ['PDD_RUNTIME_TOKEN', 'GH_TOKEN', 'GITHUB_TOKEN', 'PDD_AUTH_TOKEN', 'PDD_RUNTIME_URL', 'PDD_JIT_MODE'];
export const agentEnv = env => Object.fromEntries(Object.entries(env).filter(([name]) => !PRIVATE_ENV.includes(name)));

function clientRoot(dir) {
  return dir && existsSync(join(dir, 'src', 'runtime', MODULES.entrypoints)) ? dir : null;
}

// Find the Runtime Client: PDD_RUNTIME_CLIENT_PATH, then the bundled vendor copy, then the installed package.
function resolvePackageDir(pkgRoot) {
  try {
    const entry = pkgRoot
      ? createRequire(join(resolve(pkgRoot), 'package.json')).resolve('@promptdriven/runtime-client')
      : fileURLToPath(import.meta.resolve('@promptdriven/runtime-client'));
    return resolve(dirname(entry), '..');
  } catch {
    return null;
  }
}

export async function loadRuntimeClient({ env = process.env } = {}) {
  const candidates = [];
  const seen = new Set();
  const add = (source, dir) => {
    if (!dir) return;
    const key = source + ':' + dir;
    if (seen.has(key)) return;
    seen.add(key);
    candidates.push([source, dir]);
  };
  if (env.PDD_RUNTIME_CLIENT_PATH) add('env', resolve(env.PDD_RUNTIME_CLIENT_PATH));
  add('vendor', join(HERE, 'vendor', 'runtime-client'));
  if (env.PDD_PACKAGE_ROOT) add('package', resolvePackageDir(env.PDD_PACKAGE_ROOT));
  add('package', resolvePackageDir());
  for (const [source, dir] of candidates) {
    const root = clientRoot(dir);
    if (!root) {
      if (source === 'env') return null;
      continue;
    }
    const modules = {};
    try {
      for (const [name, file] of Object.entries(MODULES)) {
        modules[name] = await import(pathToFileURL(join(root, 'src', 'runtime', file)).href);
      }
    } catch {
      return null;
    }
    let version = null;
    try { version = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8')).version ?? null; } catch { /* unknown */ }
    return { source, version, dir: root, ...modules };
  }
  return null;
}

export function hasHostedCheckEntry(runtime) {
  return Boolean(runtime?.dir && (
    existsSync(join(runtime.dir, 'src', 'runtime-seam.mjs')) ||
    existsSync(join(runtime.dir, 'src', 'runtime', 'index.mjs'))
  ));
}

function hash(value) {
  return createHash('sha256').update(value).digest('hex');
}

export function workspaceFor(root) {
  let actual = resolve(root);
  try { actual = realpathSync(actual); } catch { /* keep the resolved path */ }
  return 'repo-' + hash(actual).slice(0, 16);
}

export const projectFor = workspace => 'local-' + hash(workspace).slice(0, 16);
const validId = value => typeof value === 'string' && /^[A-Za-z0-9_.:-]{1,160}$/.test(value);

// The repository root: the nearest folder at or above start that holds .git or prompts/, else start.
export function findRoot(start) {
  const from = resolve(start);
  for (let dir = from; ; dir = dirname(dir)) {
    if (existsSync(join(dir, '.git')) || existsSync(join(dir, 'prompts'))) return dir;
    if (dirname(dir) === dir) return from;
  }
}

// Root and workspace from --root, --workspace and PDD_JIT_WORKSPACE, which pdd sets to the repository path.
export function locate({ root, workspace } = {}, env = process.env, cwd = process.cwd()) {
  const value = env.PDD_JIT_WORKSPACE || undefined;
  const path = value && /[\\/]/.test(value) ? resolve(value) : undefined;
  const repo = resolve(root ?? path ?? findRoot(cwd));
  return { root: repo, workspace: workspace ?? (path ? workspaceFor(path) : value ?? workspaceFor(repo)) };
}

const targetKey = target => JSON.stringify([target?.path, target?.operation, target?.semantic_digest]);

function localWorld(scratch, key, initialWorld) {
  scratch.transact(key, row => Object.assign(row, { revision: '0', world: initialWorld ?? {} }));
  return {
    read: () => scratch.transact(key, row => structuredClone(row)),
    commit(change) {
      return scratch.transact(key, row => {
        if (row.revision !== change.base_revision) return false;
        row.revision = String(Number(row.revision) + 1);
        row.world = change.world;
        row.field_versions = change.field_versions;
        return true;
      });
    },
  };
}

// The same semantic identity that the Runtime Client computes from a captured upload.
export function operationTarget(protocol, row, sources) {
  const files = new Map(sources.map(({ path, bytes }) => [path, Buffer.from(bytes)]));
  return {
    path: row.path, operation: row.operation,
    semantic_digest: protocol.semanticDigest({
      prompt_path: row.path,
      files: row.files.map(file => ({ path: file.path, kind: file.kind, bytes: files.get(file.path), dependencies: file.dependencies })),
      called_interfaces: row.called_interfaces ?? {}, declared_resources: row.declared_resources ?? {},
      execution_semantics_version: 'client-jit-v1',
    }),
  };
}

// Build the host side of Client JIT: the Runtime Client's config for prepareClientJit plus the local stores.
export async function createClientJitHost(options = {}) {
  const {
    root = process.cwd(), stateDir = defaultStateDir(options.env ?? process.env), provider = 'auto', generate,
    env = process.env, now = Date.now, newId = randomUUID, hostLimits, inventoryLimits,
  } = options;
  const runtime = options.runtime ?? await loadRuntimeClient({ env });
  if (!runtime) throw Object.assign(new Error('The Runtime Client is not available'), { code: 'runtime-client-unavailable' });
  const workspace = options.workspace ?? workspaceFor(root);
  const project_id = options.projectId ?? projectFor(workspace);
  if (!validId(workspace) || !validId(project_id)) throw new TypeError('Invalid Client JIT workspace or project ID');
  const cache = options.cache ?? openArtifactCache({ stateDir });
  const ai = (provider === 'auto' || PROVIDERS.includes(provider)) && typeof generate !== 'function';
  const base = createPddModuleHost({
    provider: typeof generate === 'function' ? undefined : provider, generate, env: agentEnv(env), limits: hostLimits,
    onEvent(event) {
      if (event.event === 'generate') {
        cache.count(workspace, 'generations');
        if (event.ai) cache.count(workspace, 'ai_generations');
      } else if (event.event === 'execute' && ['returned', 'domain-error'].includes(event.status)) {
        cache.count(workspace, 'local_executions');
      }
      options.onEvent?.(event);
    },
  });
  // Bytes queued for re-validation stand in for a generation: the inventory validates and stores them, 0 AI calls.
  const reuse = new Map();
  const moduleHost = {
    ...base,
    async generate(inputs, context) {
      const key = targetKey(inputs?.target);
      if (!reuse.has(key)) return base.generate(inputs, context);
      const bytes = reuse.get(key);
      reuse.delete(key);
      cache.count(workspace, 'revalidations');
      options.onEvent?.({ event: 'revalidate', target: inputs.target });
      return bytes;
    },
  };
  for (const name of ['generator', 'python']) Object.defineProperty(moduleHost, name, { value: base[name], enumerable: false });
  const inventory = runtime.inventory.createArtifactInventory({
    enabled: true, workspace,
    limits: { retentionMs: 7 * DAY_MS, compileMs: ai ? 600_000 : 30_000, ...inventoryLimits },
  }, { cache, now, newId, moduleHost });
  const discover = createOperationsPort();
  const scratch = cache.scratch(workspace);
  const identity = {
    // One compiler identity for every generator: a validated artifact serves compile, status and test alike.
    project_id, compiler_id: 'pdd-host',
    toolchain_id: TOOLCHAIN_ID, platform: process.platform + '-' + process.arch, policy_version: POLICY_VERSION,
  };

  const targetFor = (row, sources) => operationTarget(runtime.protocol, row, sources);

  function specFor(row, capture, target = targetFor(row, capture.sources)) {
    if (!row.vectors.length) return null;
    const files = new Map(capture.sources.map(({ path, bytes }) => [path, Buffer.from(bytes)]));
    return {
      ...identity, source_digest: capture.sha256, target, vectors: row.vectors, execution_abi: runtime.localHost.SIM_AST_ABI,
      profile: row.profile, prompt: files.get(row.path).toString('utf8'),
      sources: row.files.filter(file => file.path !== row.path).map(file => ({ path: file.path, text: files.get(file.path).toString('utf8') })),
      interfaces: Object.entries(row.called_interfaces ?? {}).map(([name, value]) => ({ path: name, text: JSON.stringify(value) })),
      declared_ports: Object.values(row.declaration.bindings ?? {}).map(binding => binding.id),
    };
  }

  async function pinned(spec) {
    const probe = newId();
    try { return !!await inventory.pin(probe, spec); } finally { await inventory.release(probe); }
  }

  // The one readiness rule: the inventory pins the current spec. When only the vectors moved, the stored
  // artifact for the same exact target is validated again on this machine and, if it passes, stored again.
  async function ready(spec) {
    if (await pinned(spec)) return true;
    const bytes = base.python ? cache.artifactFor(workspace, spec.target) : null;
    if (!bytes || !(await base.validate(bytes, spec.vectors, { target: spec.target, profile: spec.profile })).approved) return false;
    const key = targetKey(spec.target);
    reuse.set(key, bytes);
    try { await inventory.compile(spec); } finally { reuse.delete(key); }
    return pinned(spec);
  }

  // Rows for config.operations plus readiness per operation, shared by the hosted Check, status, compile and test.
  async function refresh(input) {
    const rows = await discover(input);
    const capture = { sha256: input.source_digest, sources: input.sources };
    const targets = new Map();
    for (const row of rows) {
      try { targets.set(row, targetFor(row, input.sources)); } catch { /* the Runtime Client skips this row too */ }
    }
    // A changed prompt or contract gives a new semantic digest: drop the old artifact for that operation.
    cache.invalidateStale(workspace, [...targets.values()]);
    const readiness = new Map();
    for (const [row, target] of targets) {
      const spec = specFor(row, capture, target);
      readiness.set(targetKey(target), !!spec && await ready(spec));
    }
    return { rows, targets, readiness };
  }

  const config = {
    enabled: true, ...identity, inventory, moduleHost,
    async operations(input) {
      return (await refresh(input)).rows;
    },
    journal: { transact: (key, update) => scratch.transact('journal:' + key, update) },
    openWorld: ({ run_id, initial_world }) => localWorld(scratch, 'world:' + run_id, initial_world),
  };
  return {
    config, cache, moduleHost, inventory, runtime, workspace, identity, targetFor, specFor, refresh,
    close: () => { if (!options.cache) cache.close(); },
  };
}

// ---------------------------------------------------------------------------
// Local Check with Client JIT: run each Story step that has a validated artifact on this machine.
// ---------------------------------------------------------------------------

export async function localCheck(host, { root, stories = [] } = {}) {
  const { runtime, inventory, config, cache, workspace, moduleHost } = host;
  const capture = captureRepository(root);
  const files = new Map(capture.sources.map(({ path, bytes }) => [path, bytes]));
  const rows = await config.operations({ source_digest: capture.sha256, sources: capture.sources });
  const pin = randomUUID();
  const catalog = new Map();
  const capabilities = [];
  try {
    for (const row of rows) {
      let target;
      try { target = host.targetFor(row, capture.sources); } catch { continue; }
      const spec = host.specFor(row, capture, target);
      const declaration = {
        ...row.declaration, target, readFields: row.declaration.readFields ?? [], writeFields: row.declaration.writeFields ?? {},
        deleteFields: row.declaration.deleteFields ?? [], bindings: row.declaration.bindings ?? {},
        dependencies: row.declaration.dependencies ?? {},
      };
      catalog.set(row.path + '#' + row.operation, declaration);
      if (spec) {
        const capability = await inventory.pin(pin, spec);
        if (capability) capabilities.push(capability);
      }
    }
    const describe = (path, operation) => catalog.get(path + '#' + operation);
    const limits = { now: Date.now, timeMs: 5000, outputBytes: 256 * 1024, memoryBytes: 64 * 1024 * 1024 };
    const scratch = cache.scratch(workspace);
    const results = [];
    for (const { story_path, tests } of capture.stories) {
      for (const testPath of tests) {
        if (stories.length && !stories.some(name => story_path.includes(name) || testPath.includes(name))) continue;
        let scenario = null;
        try { scenario = expandScenario(parseJson(files.get(testPath).toString('utf8')), testPath, files); } catch { /* invalid */ }
        if (!scenario?.steps?.length || !scenario.criteria.length) {
          results.push({ test_path: testPath, story_path, state: 'not_run', reason: 'unsupported-scenario', steps: [] });
          continue;
        }
        const steps = scenario.steps.map(step => describe(step.entry_path, step.operation));
        if (!steps.some(entry => entry && capabilities.some(item =>
          item.target.path === entry.target.path && item.target.operation === entry.target.operation &&
          item.target.semantic_digest === entry.target.semantic_digest))) {
          results.push({ test_path: testPath, story_path, state: 'not_run', reason: 'no-local-artifact', steps: [] });
          continue;
        }
        const run_id = randomUUID();
        const session = {
          version: 1, session_id: randomUUID(), epoch: 1, client_id: randomUUID(), project_id: host.identity.project_id,
          source_digest: capture.sha256, root_owner: 'client', interpreter_only_host: true, targets: capabilities,
          expires_at: new Date(Date.now() + 30 * 60_000).toISOString(),
        };
        const pointer = runtime.root.createClientRoot({
          session, run_id, scenario_digest: runtime.protocol.scenarioDigest(files.get(testPath)),
          deadline_at: new Date(Date.now() + 10 * 60_000).toISOString(),
        }, {
          now: Date.now, journal: config.journal, describe, lookup: target => inventory.load(pin, target),
          world: localWorld(scratch, 'world:' + run_id, scenario.initial_world),
          executeArtifact(artifact, call, caps, signal) {
            const declaration = describe(call.target.path, call.target.operation);
            const scoped = { ...caps };
            if (declaration?.clock !== true) delete scoped.clock;
            if (declaration?.randomness !== true) delete scoped.randomness;
            delete scoped.invokeEffect;
            return runtime.localHost.executeArtifact(artifact, call, scoped, moduleHost, { ...limits, signal });
          },
        });
        const outcome = await pointer.check(scenario);
        results.push({
          test_path: testPath, story_path, state: outcome.state, root_owner: 'client',
          steps: outcome.steps.map(step => ({
            step_id: step.step_id, status: step.status,
            execution_kind: step.call_tree?.[0]?.attempts?.at(-1)?.execution_kind ?? null,
            ...(step.call_tree?.[0]?.attempts?.at(-1)?.fallback_reason
              ? { fallback_reason: step.call_tree[0].attempts.at(-1).fallback_reason } : {}),
          })),
        });
      }
    }
    return results;
  } finally {
    await inventory.release(pin);
  }
}

// ---------------------------------------------------------------------------
// Status, compile and invalidate
// ---------------------------------------------------------------------------

export async function operationReport(host, root) {
  const capture = captureRepository(root);
  const { rows, targets: identities, readiness } = await host.refresh({ source_digest: capture.sha256, sources: capture.sources });
  const status = host.cache.status(host.workspace).workspaces[0];
  const targets = rows.map(row => {
    const target = identities.get(row);
    return {
      path: row.path, operation: row.operation, eligible: !!target && row.vectors.length > 0, vector_source: row.vector_source,
      compiled: !!target && readiness.get(targetKey(target)) === true,
    };
  });
  return { capture, rows, status, targets };
}

// Host ports required by `@promptdriven/runtime-client`'s `runCheck` when loaded from the published npm package
// (no `src/runtime-seam.mjs` checkout wrapper).
const HOSTED_AC_HEADING = /(?<![^\n])(#{2,3})[ \t]+Acceptance(?:[ \t]+Criteria)?[ \t]*:?[ \t]*(?![^\n])/i;
const HOSTED_NON_SCENARIO_DIRS = new Set([
  'fixtures', '__fixtures__', 'mocks', '__mocks__', 'snapshots', '__snapshots__',
  'data', 'testdata', 'golden', 'cassettes',
]);
const HOSTED_NON_SCENARIO_NAME_RE =
  /^(?:\..+|cases|.*[-.]cases|app-map|.*\.app-map|pdd|tsconfig(?:\.[^/]+)?|jsconfig|package(?:-lock)?|npm-shrinkwrap|composer|biome|deno|jsr|eslint|prettier|vitest|jest|babel|firebase|firestore\.indexes|vercel|netlify|wrangler)\.json$/i;
const HOSTED_NO_TESTS =
  'No tests found. The test of Story user_stories/S.md is S.json in a test or tests folder. Run `pdd help prompting` for the Story and scenario guide.';
const HOSTED_EXIT_CODES = Object.freeze({
  passed: 0, failed: 1, unknown: 3, waiting: 3, sent: 3, partial: 3, queued: 3, running: 3, refused: 4, not_run: 5, 'not run': 5,
});

function hostedCheckPorts() {
  const byText = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
  const folders = value => value.split('/').slice(0, -1);
  const storyName = value => basename(value).replace(/\.md$/, '');
  const listed = items => (items.length < 3 ? items.join(' and ') : `${items.slice(0, -1).join(', ')} and ${items.at(-1)}`);
  const isStoryPath = path =>
    path.endsWith('.md') && folders(path).includes('user_stories') && !/^(?:plan|readme)\.md$/i.test(basename(path));
  const hasAcceptance = text =>
    typeof text === 'string' && HOSTED_AC_HEADING.test(text.replace(/^\uFEFF/, '').replace(/\r\n?/g, '\n'));
  const expectedTestPath = storyPath => {
    const parts = folders(storyPath);
    return [...parts.slice(0, parts.lastIndexOf('user_stories')), 'tests', `${storyName(storyPath)}.json`].join('/');
  };
  const isCandidateScenarioJson = path => {
    if (typeof path !== 'string' || !path.toLowerCase().endsWith('.json')) return false;
    const parts = path.replaceAll('\\', '/').split('/');
    const base = parts.at(-1) ?? '';
    const dirs = parts.slice(0, -1);
    let lastTestDir = -1;
    for (let i = dirs.length - 1; i >= 0; i -= 1) {
      const seg = dirs[i].toLowerCase();
      if (seg === 'test' || seg === 'tests') { lastTestDir = i; break; }
    }
    if (lastTestDir < 0) return false;
    if (dirs.slice(lastTestDir + 1).some(part => HOSTED_NON_SCENARIO_DIRS.has(part.toLowerCase()))) return false;
    return !HOSTED_NON_SCENARIO_NAME_RE.test(base);
  };
  const ownerNames = (name, names) => {
    const fits = names.has(name) ? [name] : [];
    for (let at = name.lastIndexOf('.'); at > 0; at = name.lastIndexOf('.', at - 1)) {
      if (names.has(name.slice(0, at))) fits.push(name.slice(0, at));
    }
    return fits;
  };
  const matchTests = (storyPaths, files) => {
    const groups = new Map(), names = new Set();
    for (const path of [...new Set(storyPaths)].sort(byText)) {
      const name = storyName(path);
      names.add(name);
      if (!groups.has(name)) groups.set(name, { stories: [], files: new Map() });
      groups.get(name).stories.push(path);
    }
    const tests = [], untested = [], orphans = [], claimed = new Set();
    for (const path of [...new Set(files)].sort(byText)) {
      if (!isCandidateScenarioJson(path)) continue;
      const base = basename(path, '.json'), owners = ownerNames(base, names);
      if (!owners.length) {
        orphans.push({ path, line: `${path} matches no Story (user_stories/**/${base}.md).` });
        continue;
      }
      if (owners.length > 1) {
        const stories = owners.flatMap(name => groups.get(name).stories).sort(byText);
        for (const name of owners) claimed.add(name);
        tests.push({ path, files: [path], story: base, storyPath: null, storyPaths: stories,
          problem: `${path} matches ${stories.length} Stories: ${listed(stories)}. Rename one.` });
        continue;
      }
      const same = groups.get(owners[0]).files;
      same.set(base, [...(same.get(base) ?? []), path]);
    }
    for (const [story, { stories, files: byName }] of groups) {
      if (!byName.size) {
        if (!claimed.has(story)) {
          untested.push(...stories.map(storyPath => ({
            story, storyPath,
            line: `${storyPath} has no test: expected ${expectedTestPath(storyPath)} (or ${story}.json in any test or tests folder).`,
          })));
        }
        continue;
      }
      const entry = (found, problem) => ({
        path: found[0], files: found, story, storyPath: stories.length === 1 ? stories[0] : null, storyPaths: stories, problem,
      });
      if (stories.length > 1) {
        const found = [...byName.values()].flat().sort(byText);
        tests.push(entry(found, `${listed(found)} ${found.length > 1 ? 'match' : 'matches'} ${stories.length} Stories: ${listed(stories)}. Rename one.`));
        continue;
      }
      for (const [base, found] of byName) {
        tests.push(entry(found, found.length > 1 ? `${stories[0]} has ${found.length} files named ${base}.json: ${listed(found)}. Keep one.` : null));
      }
    }
    const sorted = (items, key) => items.sort((a, b) => byText(a[key], b[key]));
    return { tests: sorted(tests, 'path'), untested: sorted(untested, 'storyPath'), orphans: sorted(orphans, 'path') };
  };
  const orphanSummary = orphans =>
    orphans.length === 1
      ? `Warning: ${orphans[0].line}`
      : `Warning: ${orphans.length} JSON files in test folders match no Story (the tests of user_stories/**/S.md are S.json and S.<variant>.json). pdd test --files lists them.`;
  const selectTests = (found, words = []) => {
    if (!words.length) return { selected: [...found.tests], nativeSelections: [], unknown: [], untested: [] };
    const picked = new Set(), unknown = [], untested = [];
    for (const raw of words) {
      const word = raw.replace(/^\.\//, '');
      const hits = found.tests.filter(test =>
        test.path === word || test.files?.includes(word) || test.storyPath === word || test.storyPaths?.includes(word) ||
        test.story === word || word === '.' ||
        (!word.startsWith('../') && word !== '..' &&
          [test.path, ...(test.files ?? []), ...(test.storyPaths ?? []), test.storyPath].some(path =>
            path?.startsWith(word.replace(/\/$/, '') + '/'))) ||
        basename(test.path, '.json') === word || test.storyPaths?.some(path => storyName(path) === word));
      const missing = hits.length ? [] : (found.untested ?? []).filter(item => item.storyPath === word || item.story === word);
      if (missing.length) untested.push(...missing.map(item => item.line));
      else if (!hits.length) unknown.push(raw);
      for (const hit of hits) picked.add(hit);
    }
    return { selected: found.tests.filter(test => picked.has(test)), nativeSelections: [], unknown, untested };
  };
  const whyNoTests = (root, visible, found, ports = {}) => {
    const resolved = found ?? ports.discoverTests(root, [...visible]);
    const files = [...visible].filter(path => ports.allowsPath(root, path)).sort();
    const why = [...(resolved.untested ?? []), ...(resolved.orphans ?? [])].map(item => item.line);
    for (const path of files.filter(file => file.endsWith('.prompt'))) {
      why.push(`PDD prompts must end in .prompt.md: rename ${path} to ${path}.md.`);
    }
    return why.length > 5 ? [...why.slice(0, 5), `…and ${why.length - 5} more`] : why;
  };
  const exitFor = value => {
    const state = typeof value === 'string' ? value : value?.overall ?? value?.state;
    return typeof state === 'string' && Object.hasOwn(HOSTED_EXIT_CODES, state) ? HOSTED_EXIT_CODES[state] : 3;
  };
  const exitCodeFor = (outcomes, options, ports = {}) => exitFor(ports.outcomeOverall(outcomes, options));
  return {
    isStoryPath, hasAcceptance, expectedTestPath, matchTests, orphanSummary, selectTests, whyNoTests,
    NO_TESTS: HOSTED_NO_TESTS, noTestsMessage: HOSTED_NO_TESTS, exitFor, exitCodeFor, promptTestsLabel: 'Prompt tests',
  };
}

// A hosted Check through the Runtime Client's own Check path, with this host as its Client JIT config. Cold steps go
// to the hosted interpreter; compile hints compile here; validated artifacts run on this machine. The token stays in
// the gh port and request headers: it never reaches stdout, the agent or the sandbox.
export async function hostedCheck(host, { root, stories = [], env, stateDir, origin, token, stderr }) {
  const seamPath = join(host.runtime.dir ?? '', 'src', 'runtime-seam.mjs');
  const pkgIndexPath = join(host.runtime.dir ?? '', 'src', 'runtime', 'index.mjs');
  let runHostedCheck = null;
  let extraPorts = {};
  if (host.runtime.dir && existsSync(seamPath)) {
    const seam = await import(pathToFileURL(seamPath).href);
    if (typeof seam.runCheck === 'function') runHostedCheck = seam.runCheck;
  } else if (host.runtime.dir && existsSync(pkgIndexPath)) {
    const pkg = await import(pathToFileURL(pkgIndexPath).href);
    if (typeof pkg.runCheck === 'function') {
      runHostedCheck = pkg.runCheck;
      extraPorts = hostedCheckPorts();
    }
  }
  if (!runHostedCheck) {
    return { error: { code: 'hosted-check-unavailable', message: 'This Runtime Client has no hosted Check entry. ' +
      'Pass --offline, or set PDD_RUNTIME_CLIENT_PATH to a Runtime Client checkout.' } };
  }
  const redact = text => String(text).split(token).join('[redacted]');
  const gh = findExecutable('gh', env);
  let output = '';
  const exitCode = await runHostedCheck({ words: stories, cwd: root, options: { '--json': true } }, {
    ...extraPorts,
    env: { ...agentEnv(env), PDD_RUNTIME_URL: origin, PDD_STATE_DIR: stateDir },
    clientJit: host.config,
    stdout: { write: chunk => { output += chunk; return true; } },
    stderr: { write: chunk => stderr.write(redact(chunk)) },
    gh: args => args[0] === 'auth' && args[1] === 'token' ? { status: 0, stdout: token + '\n', stderr: '' }
      : gh ? spawnSync(gh, args, { encoding: 'utf8', env: { ...agentEnv(env), GH_TOKEN: token } })
        : { status: 1, stdout: '', stderr: 'gh is not on PATH' },
  });
  // runCheck returns after the compile that a hint from this Check started, so status shows it at once.
  let report = null;
  try { report = parseJson(output); } catch { /* reported below */ }
  if (!report || !Array.isArray(report.rows)) {
    return { error: { code: 'hosted-check-failed', message: 'The hosted Check gave no report (exit ' + exitCode + ').' } };
  }
  const rows = report.rows.map(row => {
    const receipt = row.client_jit_receipt;
    const steps = (receipt?.steps ?? []).map(step => ({
      step_id: step.step_id, status: step.status,
      execution_kind: step.call_tree?.[0]?.attempts?.at(-1)?.execution_kind ?? null,
    }));
    return {
      test_path: row.test, story: row.story, state: String(row.state).replace(' ', '_'), route: receipt ? 'client' : 'hosted',
      ...(row.reason?.message ? { reason: redact(row.reason.message) } : {}), steps,
    };
  });
  return { rows, exitCode };
}

// A readable reason for a generate or validate event that ends without an artifact, or null.
function rejection(event) {
  if (event.event === 'generate' && !event.ok && event.code) return { code: event.code, message: event.reason ?? event.code };
  if (event.event !== 'validate' || event.approved !== false) return null;
  const message = event.code === 'vector-mismatch'
    ? 'The artifact gave a different outcome for approved vector ' + (event.vector + 1) + ' of ' + event.vectors + '.'
    : event.code === 'profile-not-covered' ? "The artifact uses a capability outside the operation's profile."
      : String(event.code).startsWith('ast-') ? 'The artifact uses Python that the sandbox does not allow (' + event.code + ')' +
        (event.reason ? ': ' + event.reason : '.')
        : 'Validation rejected the artifact (' + event.code + ').';
  return { code: event.code, message };
}

export function thermometer({ percent, compiled, eligible, artifacts, invalidated = 0, saved, generations }) {
  const width = 20;
  const filled = percent === null ? 0 : Math.round(percent / 100 * width);
  const bar = '#'.repeat(filled) + '.'.repeat(width - filled);
  return [
    'Client JIT  [' + bar + '] ' + (percent === null ? '--' : percent + '%') + ' compiled',
    '  ' + (eligible === null ? 'Operation identities need the Runtime Client.'
      : compiled + ' of ' + eligible + ' eligible operations have a validated local artifact.'),
    '  ' + artifacts + ' cached artifact' + (artifacts === 1 ? '' : 's') + ' · ' + invalidated + ' invalidated · ' +
      saved + ' AI call' + (saved === 1 ? '' : 's') +
      ' saved · ' + generations + ' AI generation' + (generations === 1 ? '' : 's'),
  ].join('\n');
}

function parseArgs(argv) {
  const options = { _: [] };
  const valued = new Set(['--root', '--state-dir', '--workspace', '--project-id', '--provider', '--operation', '--story']);
  for (let index = 0; index < argv.length; index++) {
    const arg = argv[index];
    if (valued.has(arg)) {
      if (index + 1 >= argv.length) throw new Error(arg + ' needs a value');
      options[arg.slice(2)] = argv[++index];
    } else if (arg.includes('=') && valued.has(arg.split('=')[0])) {
      options[arg.split('=')[0].slice(2)] = arg.slice(arg.indexOf('=') + 1);
    } else if (['--json', '--all', '--force', '--offline', '--help', '-h'].includes(arg)) {
      options[arg.replace(/^-+/, '')] = true;
    } else if (arg.startsWith('-')) {
      throw new Error('Unknown option ' + arg);
    } else {
      options._.push(arg);
    }
  }
  return options;
}

// PATH#OPERATION names one operation and a PATH every operation of that prompt. With a PROMPT operand,
// or when the value has no "/" and no ".md", a bare value is an operation name.
function splitOperation(value, prompt) {
  if (typeof value !== 'string' || !value || value.startsWith('#') || value.endsWith('#')) {
    throw new Error('--operation needs OP, PATH or PATH#OP');
  }
  const index = value.lastIndexOf('#');
  if (index > 0) return { path: value.slice(0, index), operation: value.slice(index + 1) };
  if (prompt) return { path: prompt, operation: value };
  return value.includes('/') || value.endsWith('.md') ? { path: value } : { operation: value };
}

const selected = (only, row) => !only ||
  ((only.path === undefined || row.path === only.path) && (only.operation === undefined || row.operation === only.operation));

export const USAGE = `Usage: node runtime-jit/bridge.mjs <command> [options]

Commands:
  status                 Show the Client JIT thermometer for this repository.
  compile                Generate and validate local artifacts for operations with approved vectors.
  compile [PROMPT]       Limit compile to one prompt (with --operation OP, one operation).
  invalidate [PROMPT]    Remove cached artifacts (PROMPT, --operation or --all).
  test [STORY...]        Run Story scenarios locally with validated artifacts (Check with Client JIT).

Options:
  --json                 Print one JSON object on stdout.
  --root DIR             Repository root (default: current folder).
  --state-dir DIR        State folder (default: PDD_STATE_DIR or ~/.local/state/pdd).
  --workspace ID         Inventory workspace (default: PDD_JIT_WORKSPACE, else derived from the repository path).
  --project-id ID        Project ID for hosted compile hints.
  --provider NAME        auto (default), builtin, codex, pdd-codex, claude or pdd-claude (compile only).
                         auto uses an authored sim-ast block, else the first of pdd-codex, codex,
                         pdd-claude or claude on PATH.
  --operation OP         Limit compile to one operation: OP (with PROMPT), PATH#OP or PATH.
                         invalidate accepts PATH#OP or PATH.
  --force                compile: drop the selected artifacts first and compile again.
  --all                  invalidate: remove every artifact of the workspace.
  --story NAME           Limit test to Stories or scenario files whose path contains NAME.
  --offline              test: run only on this machine (no network), even when PDD_RUNTIME_URL is set.

With PDD_RUNTIME_URL set, test runs hosted Checks through the Runtime Client: cold steps use the hosted
interpreter, compile hints compile here, and validated artifacts run on this machine. The sign-in token
comes from PDD_RUNTIME_TOKEN, GH_TOKEN or GITHUB_TOKEN.
`;

export async function runBridge(argv, { env = process.env, stdout = process.stdout, stderr = process.stderr } = {}) {
  let options;
  try { options = parseArgs(argv); }
  catch (error) {
    stderr.write(error.message + '\n' + USAGE);
    return EXIT.usage;
  }
  const [command, ...operands] = options._;
  if (options.help || options.h || !command) {
    stdout.write(USAGE);
    return command || options.help || options.h ? EXIT.ok : EXIT.usage;
  }
  if (!['status', 'compile', 'invalidate', 'test'].includes(command)) {
    stderr.write('Unknown command ' + command + '\n' + USAGE);
    return EXIT.usage;
  }
  const { root, workspace } = locate(options, env);
  const stateDir = options['state-dir'] ?? defaultStateDir(env);
  const projectId = options['project-id'] ?? (env.PDD_JIT_PROJECT_ID || undefined);
  for (const [name, value] of [['workspace', workspace], ['project', projectId ?? 'local']]) {
    if (validId(value)) continue;
    stderr.write('Invalid ' + name + ' ID ' + JSON.stringify(value) + ': use 1 to 160 of A-Z a-z 0-9 _ . : -' +
      (name === 'workspace' ? ', or a repository path' : '') + '\n');
    return EXIT.usage;
  }
  if ((command === 'status' && operands.length) || (command === 'compile' && operands.length > 1)) {
    stderr.write(command + ' takes ' + (command === 'status' ? 'no' : 'at most one') + ' positional argument\n' + USAGE);
    return EXIT.usage;
  }
  const provider = options.provider ?? 'auto';
  if (!['auto', 'builtin', ...PROVIDERS].includes(provider)) {
    stderr.write('Unknown provider ' + provider + '\n');
    return EXIT.usage;
  }
  const emit = (code, payload, text) => {
    if (options.json) stdout.write(stringifyJson({ schema: BRIDGE_SCHEMA, command, ...payload }) + '\n');
    else stdout.write(text + '\n');
    return code;
  };
  const unavailable = (code, message) => emit(EXIT.unavailable, { ok: false, error: { code, message } }, message);

  if (command === 'invalidate') {
    let target;
    try {
      if (operands.length > 1 || (operands.length && options.operation)) throw new Error('invalidate takes one PROMPT or --operation');
      target = options.operation ? splitOperation(options.operation) : operands[0] ? { path: operands[0] } : undefined;
      if (target && target.path === undefined) throw new Error('invalidate --operation needs PATH or PATH#OP');
    } catch (error) {
      stderr.write(error.message + '\n');
      return EXIT.usage;
    }
    if (!!options.all === !!target) {
      stderr.write('invalidate needs exactly one of PROMPT, --operation PATH[#OPERATION] or --all\n');
      return EXIT.usage;
    }
    const cache = openArtifactCache({ stateDir });
    try {
      const { removed } = cache.invalidate(workspace, target ?? {});
      return emit(EXIT.ok, { ok: true, workspace, removed },
        'Removed ' + removed.length + ' cached artifact' + (removed.length === 1 ? '' : 's') + '.');
    } finally {
      cache.close();
    }
  }

  const runtime = await loadRuntimeClient({ env });
  const python = findExecutable('python3', env);
  if (command === 'status' && !runtime) {
    const cache = openArtifactCache({ stateDir });
    try {
      const status = cache.status(workspace).workspaces[0];
      const saved = status.counters.local_executions ?? 0;
      const generations = status.counters.ai_generations ?? 0;
      const invalidated = status.counters.invalidated ?? 0;
      return emit(EXIT.ok, {
        ok: true, workspace, state_path: cache.path, runtime_client: { available: false }, python: { available: !!python },
        operations: null, percent_compiled: null, artifacts: status.artifacts, invalidated, ai_calls_saved: saved,
        ai_generations: generations, targets: status.targets,
      }, thermometer({ percent: null, compiled: 0, eligible: null, artifacts: status.artifacts, invalidated, saved, generations }));
    } finally {
      cache.close();
    }
  }
  if (!runtime) return unavailable('runtime-client-unavailable', 'The Runtime Client is not available. Set PDD_RUNTIME_CLIENT_PATH or install @promptdriven/runtime-client.');
  if (!python && command !== 'status') return unavailable('python-unavailable', 'Python 3 is not on PATH.');

  // test: hosted with local Client JIT when PDD_RUNTIME_URL is set, else (or with --offline) local only.
  const origin = env.PDD_RUNTIME_URL?.trim() || null;
  const mode = command === 'test' && origin && !options.offline ? 'hosted' : 'offline';
  const token = env.PDD_RUNTIME_TOKEN || env.GH_TOKEN || env.GITHUB_TOKEN || '';
  if (mode === 'hosted' && !token) {
    return emit(EXIT.unavailable, { ok: false, mode, error: { code: 'runtime-auth-missing',
      message: 'Hosted Client JIT needs a sign-in: run gh auth login (pdd passes it as PDD_RUNTIME_TOKEN), or pass --offline.' } },
    'Hosted Client JIT needs a sign-in: run gh auth login (pdd passes it as PDD_RUNTIME_TOKEN), or pass --offline.');
  }
  let notice = null;
  const host = await createClientJitHost({
    root, stateDir, workspace, projectId, provider, runtime, env,
    onEvent: event => { notice = rejection(event) ?? notice; },
  });
  try {
    if (command === 'status') {
      const report = await operationReport(host, root);
      const eligible = report.targets.filter(target => target.eligible).length;
      const compiled = report.targets.filter(target => target.eligible && target.compiled).length;
      const percent = eligible ? Math.round(compiled / eligible * 100) : 0;
      const saved = report.status.counters.local_executions ?? 0;
      const generations = report.status.counters.ai_generations ?? 0;
      const invalidated = report.status.counters.invalidated ?? 0;
      return emit(EXIT.ok, {
        ok: true, workspace, state_path: host.cache.path,
        runtime_client: { available: true, source: runtime.source, version: runtime.version }, python: { available: !!python },
        operations: { total: report.targets.length, eligible, compiled }, percent_compiled: percent,
        artifacts: report.status.artifacts, invalidated, ai_calls_saved: saved, ai_generations: generations, targets: report.targets,
      }, thermometer({ percent, compiled, eligible, artifacts: report.status.artifacts, invalidated, saved, generations }));
    }

    if (command === 'compile') {
      let only;
      try {
        only = options.operation ? splitOperation(options.operation, operands[0])
          : operands[0] ? { path: operands[0] } : undefined;
      }
      catch (error) {
        stderr.write(error.message + '\n');
        return EXIT.usage;
      }
      const capture = captureRepository(root);
      const rows = await host.config.operations({ source_digest: capture.sha256, sources: capture.sources });
      if (options.force) {
        for (const row of rows.filter(item => selected(only, item))) {
          host.cache.invalidate(workspace, { path: row.path, operation: row.operation });
        }
      }
      const results = [];
      for (const row of rows) {
        if (!selected(only, row)) continue;
        let spec = null;
        try { spec = host.specFor(row, capture); } catch { /* an incomplete closure cannot compile */ }
        if (!spec) {
          results.push({ path: row.path, operation: row.operation, status: row.vectors.length ? 'ineligible' : 'no-vectors' });
          continue;
        }
        notice = null;
        const outcome = await host.inventory.compile(spec);
        results.push({
          path: row.path, operation: row.operation, status: outcome.status,
          ...(notice && outcome.status !== 'ready' ? { reason: notice.message, error: notice } : {}),
        });
      }
      const counters = host.cache.counters(workspace);
      const compiledAll = results.every(item => item.status === 'ready' || item.status === 'no-vectors');
      return emit(compiledAll ? EXIT.ok : EXIT.failed, {
        ok: compiledAll, workspace, provider, results, ai_generations: counters.ai_generations ?? 0,
      }, results.map(item => item.path + '#' + item.operation + ': ' + item.status +
        (item.error ? ' (' + item.error.message + ')' : '')).join('\n') || 'No prompt operations found.');
    }

    const stories = [...operands, ...(options.story ? [options.story] : [])];
    if (mode === 'hosted') {
      const report = await hostedCheck(host, { root, stories, env, stateDir, origin, token, stderr });
      if (report.error) return emit(EXIT.unavailable, { ok: false, mode, error: report.error }, report.error.message);
      const { rows } = report;
      const counts = { passed: 0, failed: 0, not_run: 0, other: 0 };
      for (const row of rows) counts[row.state in counts ? row.state : 'other']++;
      const localSteps = rows.flatMap(row => row.steps).filter(step => step.execution_kind === 'local-jit').length;
      const code = counts.failed ? EXIT.failed : rows.length && counts.passed === rows.length ? EXIT.ok : EXIT.notProved;
      return emit(code, {
        ok: code === EXIT.ok, mode, workspace, rows, runtime_exit_code: report.exitCode,
        summary: { ...counts, local_steps: localSteps, ai_calls_saved: localSteps,
          hosted_rows: rows.filter(row => row.route === 'hosted').length },
      }, rows.map(row => row.test_path + ': ' + row.state + ' (' + row.route + ')' + (row.reason ? ' ' + row.reason : '')).join('\n') +
        '\n' + localSteps + ' step' + (localSteps === 1 ? '' : 's') + ' ran locally with Client JIT.');
    }
    const rows = await localCheck(host, { root, stories });
    const counts = { passed: 0, failed: 0, not_run: 0, other: 0 };
    for (const row of rows) counts[row.state in counts ? row.state : 'other']++;
    const localSteps = rows.flatMap(row => row.steps).filter(step => step.execution_kind === 'local-jit').length;
    const code = counts.failed ? EXIT.failed : rows.length && counts.passed === rows.length ? EXIT.ok : EXIT.notProved;
    return emit(code, {
      ok: code === EXIT.ok, mode, workspace, rows, summary: { ...counts, local_steps: localSteps, ai_calls_saved: localSteps },
    }, rows.map(row => row.test_path + ': ' + row.state + (row.reason ? ' (' + row.reason + ')' : '')).join('\n') +
      '\n' + localSteps + ' step' + (localSteps === 1 ? '' : 's') + ' ran locally with Client JIT.');
  } finally {
    host.close();
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  try {
    process.exitCode = await runBridge(process.argv.slice(2));
  } catch (error) {
    const argv = process.argv.slice(2);
    const message = 'The Client JIT bridge stopped: ' + String(error?.message ?? error).slice(0, 300);
    if (argv.includes('--json')) {
      process.stdout.write(stringifyJson({ schema: BRIDGE_SCHEMA, command: argv.find(arg => !arg.startsWith('-')) ?? null,
        ok: false, error: { code: 'bridge-failed', message } }) + '\n');
    } else {
      process.stderr.write(message + '\n');
    }
    process.exitCode = EXIT.internal;
  }
}
