#!/usr/bin/env node
// Prompt: prompts/cli/client-jit-host.prompt.md

import { spawnSync } from 'node:child_process';
import { createHash, randomUUID } from 'node:crypto';
import { existsSync, readFileSync, realpathSync } from 'node:fs';
import { createRequire } from 'node:module';
import { basename, dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { defaultStateDir, openArtifactCache } from './cache.mjs';
import { createHostExecuteReal } from './execute-real.mjs';
import {
  COMPILER_UNKNOWN, createPddModuleHost, evaluateCompilerReceipt, findExecutable,
  isSafeRequestedSetting, normalizeRequestedSetting, parseJson, PROVIDERS, sanitizeProvenance,
  stringifyJson, validateCompilerSettings,
} from './module-host.mjs';
import { captureRepository, createOperationsPort, expandScenario } from './operations.mjs';
import {
  buildHostPorts, compareSemver, createAuthoredLineCountPort, findManagedRuntimeClient,
  installCompiledScenarioOverlay, measurePreOverlayAuthoredLineCounts,
} from './runtime-runner.mjs';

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
// Keep private bridge settings out of the hosted Check adapter's environment.
const PRIVATE_ENV = [
  'PDD_RUNTIME_TOKEN', 'GH_TOKEN', 'GITHUB_TOKEN', 'PDD_AUTH_TOKEN', 'PDD_RUNTIME_URL', 'PDD_JIT_MODE',
  'PDD_COMPILED_SCENARIOS_FILE', 'PDD_COMPILED_SCENARIOS',
];
const hostedCheckEnv = env => Object.fromEntries(Object.entries(env).filter(([name]) => !PRIVATE_ENV.includes(name)));

// The installed compiler needs its own sign-in and configuration. Repository
// test commands under pdd prove use a separate, stricter environment policy.
const COMPILER_PROVIDER_PREFIX = /^(?:ANTHROPIC|OPENAI|AWS|GOOGLE|GEMINI)_/;
const COMPILER_SETTINGS = new Set([
  'CLAUDE_CONFIG_DIR', 'CLAUDE_CODE_USE_BEDROCK', 'CLAUDE_CODE_USE_VERTEX', 'CLAUDE_CODE_USE_FOUNDRY',
  'CODEX_HOME', 'PDD_STATE_DIR', 'PDD_NATIVE_BIN_DIR', 'PDD_CODEX_BIN', 'PDD_CLAUDE_BIN',
  'PDD_CODEX_RUNTIME_ROOT', 'PDD_CLAUDE_RUNTIME_ROOT', 'GH_TOKEN', 'GITHUB_TOKEN',
]);
const PRIVATE_COMPILER_PREFIX = /^(?:GH_|GITHUB_|CLAUDE_CODE_|CODEX_|ANTIGRAVITY_|HERDR_|PDD_|STRIPE_)/;
const SECRET_COMPILER_SUFFIX = /_(?:TOKEN|SECRET|API_KEY|PASSWORD)$/;
const PRIVATE_COMPILER_SETTINGS = new Set([
  'CLAUDECODE', 'CLAUDE_PID', 'SSH_AUTH_SOCK', 'SSH_AGENT_PID', 'GPG_AGENT_INFO',
  'DATABASE_URL', 'NODE_TEST_CONTEXT', 'NODE_OPTIONS', 'BASH_ENV', 'ENV',
]);

export function agentEnv(env) {
  return Object.fromEntries(Object.entries(env).filter(([name]) => {
    const key = name.toUpperCase();
    if (COMPILER_PROVIDER_PREFIX.test(key) || COMPILER_SETTINGS.has(key)) return true;
    return !PRIVATE_COMPILER_PREFIX.test(key)
      && !SECRET_COMPILER_SUFFIX.test(key)
      && !PRIVATE_COMPILER_SETTINGS.has(key);
  }));
}

function clientRoot(dir) {
  return dir && existsSync(join(dir, 'src', 'runtime', MODULES.entrypoints)) ? dir : null;
}

// Find the Runtime Client: PDD_RUNTIME_CLIENT_PATH (fail-closed), else higher SemVer between
// managed ~/.pdd/runtime-client/current and bundled vendor/package copies.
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

function readPackageVersion(dir) {
  try {
    return JSON.parse(readFileSync(join(dir, 'package.json'), 'utf8')).version ?? null;
  } catch {
    return null;
  }
}

async function importClientModules(source, root) {
  const modules = {};
  try {
    for (const [name, file] of Object.entries(MODULES)) {
      modules[name] = await import(pathToFileURL(join(root, 'src', 'runtime', file)).href);
    }
  } catch {
    return null;
  }
  return { source, version: readPackageVersion(root), dir: root, ...modules };
}

export async function loadRuntimeClient({ env = process.env } = {}) {
  if (env.PDD_RUNTIME_CLIENT_PATH) {
    const root = clientRoot(resolve(env.PDD_RUNTIME_CLIENT_PATH));
    return root ? importClientModules('env', root) : null;
  }
  if (env.PDD_RESOLVED_RUNTIME_CLIENT_DIR) {
    const root = clientRoot(resolve(env.PDD_RESOLVED_RUNTIME_CLIENT_DIR));
    if (root) {
      return importClientModules(env.PDD_RESOLVED_RUNTIME_CLIENT_SOURCE || 'resolved', root);
    }
  }
  const bundledCandidates = [];
  const seen = new Set();
  const add = (source, dir) => {
    if (!dir) return;
    const abs = resolve(dir);
    if (seen.has(abs)) return;
    seen.add(abs);
    bundledCandidates.push([source, abs]);
  };
  add('vendor', join(HERE, 'vendor', 'runtime-client'));
  if (env.PDD_PACKAGE_ROOT) add('package', resolvePackageDir(env.PDD_PACKAGE_ROOT));
  add('package', resolvePackageDir());
  let bundled = null;
  for (const [source, dir] of bundledCandidates) {
    const root = clientRoot(dir);
    if (root) {
      bundled = { source, dir: root, version: readPackageVersion(root) };
      break;
    }
  }
  const managedRaw = findManagedRuntimeClient(env);
  const managed = managedRaw && clientRoot(managedRaw.dir) ? managedRaw : null;
  const chosen = managed && bundled
    ? (compareSemver(managed.version, bundled.version) > 0 ? managed : bundled)
    : (managed ?? bundled);
  if (!chosen) return null;
  return importClientModules(chosen.source, chosen.dir);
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
    model = null, effort = null, strictCompiler = false, trackCompiler = false,
    env = process.env, now = Date.now, newId = randomUUID, hostLimits, inventoryLimits,
  } = options;
  const runtime = options.runtime ?? await loadRuntimeClient({ env });
  if (!runtime) throw Object.assign(new Error('The Runtime Client is not available'), { code: 'runtime-client-unavailable' });
  const workspace = options.workspace ?? workspaceFor(root);
  const project_id = options.projectId ?? projectFor(workspace);
  if (!validId(workspace) || !validId(project_id)) throw new TypeError('Invalid Client JIT workspace or project ID');
  const cache = options.cache ?? openArtifactCache({ stateDir });
  const ai = (provider === 'auto' || PROVIDERS.includes(provider)) && typeof generate !== 'function';
  // Pending sanitized provenance keyed by BOTH exact target identity AND artifact_digest so identical
  // artifact bytes across distinct targets can never cross-attach provenance, and attachment happens
  // atomically inside the same SQLite transaction that commits the accepted record.
  const provenanceKey = (target, digest) => `${targetKey(target)}@${digest}`;
  const pendingProvenance = new Map();
  let activePolicyBackoffKey = null;
  let suppressPolicyBackoffForKey = null;
  const base = createPddModuleHost({
    provider: typeof generate === 'function' ? undefined : provider, generate,
    model, effort, strictCompiler, trackCompiler,
    env: agentEnv(env), limits: hostLimits,
    onEvent(event) {
      if (event.event === 'generate') {
        cache.count(workspace, 'generations');
        if (event.ai) cache.count(workspace, 'ai_generations');
        if (event.ok && event.artifact_digest && event.target && event.compiler?.provenance) {
          const clean = sanitizeProvenance(event.compiler.provenance);
          if (clean) pendingProvenance.set(provenanceKey(event.target, event.artifact_digest), clean);
        } else if (!event.ok && (
          event.code === 'unsupported_compiler_setting'
          || event.code === 'compiler_mismatch'
          || event.code === 'compiler_unverified'
        )) {
          suppressPolicyBackoffForKey = activePolicyBackoffKey;
        }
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
  const atomicCache = {
    ...cache,
    transact(ws, update) {
      return cache.transact(ws, state => {
        const beforeRetry = new Map(
          Object.entries(state.records ?? {})
            .filter(([, entry]) => entry && !entry.record && entry.retryAt !== undefined)
            .map(([k, entry]) => [k, { ...entry }]),
        );
        const result = update(state);
        if (state.records && pendingProvenance.size > 0) {
          for (const entry of Object.values(state.records)) {
            const target = entry?.record?.target;
            const digest = entry?.record?.artifact_digest;
            if (!target || !digest || entry.compiler_provenance) continue;
            const pkey = provenanceKey(target, digest);
            if (pendingProvenance.has(pkey)) {
              entry.compiler_provenance = pendingProvenance.get(pkey);
              pendingProvenance.delete(pkey);
            }
          }
        }
        if (suppressPolicyBackoffForKey && suppressPolicyBackoffForKey === activePolicyBackoffKey && result?.status === 'rejected' && state.records) {
          suppressPolicyBackoffForKey = null;
          for (const [k, entry] of Object.entries(state.records)) {
            if (entry && !entry.record && entry.retryAt !== undefined) {
              const prev = beforeRetry.get(k);
              if (!prev) delete state.records[k];
              else if (prev.retryAt !== entry.retryAt) state.records[k] = prev;
            }
          }
        }
        return result;
      });
    },
  };
  const inventory = runtime.inventory.createArtifactInventory({
    enabled: true, workspace,
    limits: { retentionMs: 7 * DAY_MS, compileMs: ai ? 600_000 : 30_000, ...inventoryLimits },
  }, { cache: atomicCache, now, newId, moduleHost });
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
    const prevRec = cache.readyRecord(workspace, spec.target);
    const bytes = base.python ? cache.artifactFor(workspace, spec.target) : null;
    if (!bytes || !(await base.validate(bytes, spec.vectors, { target: spec.target, profile: spec.profile })).approved) return false;
    const digest = createHash('sha256').update(bytes).digest('hex');
    const pkey = provenanceKey(spec.target, digest);
    if (prevRec?.provenance && prevRec.artifact_digest === digest) {
      const clean = sanitizeProvenance(prevRec.provenance);
      if (clean) pendingProvenance.set(pkey, clean);
    }
    const key = targetKey(spec.target);
    reuse.set(key, bytes);
    try { await inventory.compile(spec); } finally {
      reuse.delete(key);
      pendingProvenance.delete(pkey);
    }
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
  async function compileTarget(spec) {
    const tkey = targetKey(spec.target);
    activePolicyBackoffKey = tkey;
    suppressPolicyBackoffForKey = null;
    try {
      return await inventory.compile(spec);
    } finally {
      if (activePolicyBackoffKey === tkey) activePolicyBackoffKey = null;
      if (suppressPolicyBackoffForKey === tkey) suppressPolicyBackoffForKey = null;
    }
  }

  return {
    config, cache, moduleHost, inventory, runtime, workspace, identity, targetFor, specFor, refresh, ready, compileTarget,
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
        let scenarioError = null;
        try { scenario = expandScenario(parseJson(files.get(testPath).toString('utf8')), testPath, files); }
        catch (error) { scenarioError = error; }
        if (!scenario?.steps?.length || !scenario.criteria.length) {
          results.push({
            test_path: testPath, story_path, state: 'not_run', reason: 'unsupported-scenario',
            ...(scenarioError ? { error: { code: scenarioError.code ?? 'unsupported-scenario', message: scenarioError.message } } : {}),
            steps: [],
          });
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

// A hosted Check through the Runtime Client's own Check path, with this host as its Client JIT config. Cold steps go
// to the hosted interpreter; compile hints compile here; validated artifacts run on this machine. The token stays in
// the gh port and request headers: it never reaches stdout, the agent or the sandbox.
export async function hostedCheck(host, {
  root,
  stories = [],
  env,
  stateDir,
  origin,
  token,
  stderr,
  authoredLineCount = null,
  realCode = undefined,
  hostExecutable = undefined,
}) {
  const seamPath = join(host.runtime.dir ?? '', 'src', 'runtime-seam.mjs');
  const pkgIndexPath = join(host.runtime.dir ?? '', 'src', 'runtime', 'index.mjs');
  let runHostedCheck = null;
  let extraPorts = {};
  if (host.runtime.dir && existsSync(seamPath)) {
    const seam = await import(pathToFileURL(seamPath).href);
    if (typeof seam.runCheck === 'function') {
      runHostedCheck = seam.runCheck;
      if (typeof seam.captureSource === 'function') {
        const wrapped = buildHostPorts({ env, activeVersion: host.runtime.version, runtimeMod: seam, payloadCwd: root, authoredLineCount });
        extraPorts = {
          captureSource: wrapped.captureSource, capture: wrapped.capture, fetch: wrapped.fetch,
          ...(wrapped.authoredLineCount ? { authoredLineCount: wrapped.authoredLineCount } : {}),
        };
      }
    }
  } else if (host.runtime.dir && existsSync(pkgIndexPath)) {
    const pkg = await import(pathToFileURL(pkgIndexPath).href);
    if (typeof pkg.runCheck === 'function') {
      runHostedCheck = pkg.runCheck;
      extraPorts = buildHostPorts({ env, activeVersion: host.runtime.version, runtimeMod: pkg, payloadCwd: root, authoredLineCount });
    }
  }
  if (!runHostedCheck) {
    return { error: { code: 'hosted-check-unavailable', message: 'This Runtime Client has no hosted Check entry. ' +
      'Pass --offline, or set PDD_RUNTIME_CLIENT_PATH to a Runtime Client checkout.' } };
  }
  const redact = text => String(text).split(token).join('[redacted]');
  const gh = findExecutable('gh', env);
  const ownedExecuteReal = realCode && !host?.config?.executeReal
    ? createHostExecuteReal({ realCode, hostExecutable: hostExecutable ?? findExecutable('pdd', env), env })
    : undefined;
  const effectiveExecuteReal = host?.config?.executeReal ?? ownedExecuteReal;
  const effectiveClientJit = effectiveExecuteReal
    ? { ...host.config, executeReal: effectiveExecuteReal }
    : host.config;
  let output = '';
  let exitCode;
  try {
    exitCode = await runHostedCheck(
      {
        words: stories,
        cwd: root,
        options: { '--json': true },
        ...(realCode ? { realCode } : {}),
      },
      {
        ...extraPorts,
        env: { ...hostedCheckEnv(env), PDD_RUNTIME_URL: origin, PDD_STATE_DIR: stateDir },
        clientJit: effectiveClientJit,
        ...(effectiveExecuteReal ? { executeReal: effectiveExecuteReal } : {}),
        stdout: { write: chunk => { output += chunk; return true; } },
        stderr: { write: chunk => stderr.write(redact(chunk)) },
        gh: args => args[0] === 'auth' && args[1] === 'token' ? { status: 0, stdout: token + '\n', stderr: '' }
          : gh ? spawnSync(gh, args, { encoding: 'utf8', env: { ...hostedCheckEnv(env), GH_TOKEN: token } })
            : { status: 1, stdout: '', stderr: 'gh is not on PATH' },
      },
    );
  } finally {
    await ownedExecuteReal?.close?.();
  }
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
  const valued = new Set([
    '--root', '--state-dir', '--workspace', '--project-id', '--provider', '--operation', '--story',
    '--model', '--effort',
  ]);
  for (let index = 0; index < argv.length; index++) {
    const arg = argv[index];
    if (valued.has(arg)) {
      if (index + 1 >= argv.length) throw new Error(arg + ' needs a value');
      options[arg.slice(2)] = argv[++index];
    } else if (arg.includes('=') && valued.has(arg.split('=')[0])) {
      options[arg.split('=')[0].slice(2)] = arg.slice(arg.indexOf('=') + 1);
    } else if (['--json', '--all', '--force', '--offline', '--strict-compiler', '--help', '-h'].includes(arg)) {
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

function loadCompiledScenarioOverlay(env) {
  let compiled = null;
  if (env.PDD_COMPILED_SCENARIOS_FILE) {
    try {
      compiled = JSON.parse(readFileSync(env.PDD_COMPILED_SCENARIOS_FILE, 'utf8'));
    } catch { /* ignore unreadable overlay */ }
  } else if (env.PDD_COMPILED_SCENARIOS) {
    try {
      compiled = JSON.parse(env.PDD_COMPILED_SCENARIOS);
    } catch { /* ignore invalid JSON */ }
  }
  const preOverlayCounts = measurePreOverlayAuthoredLineCounts(compiled, readFileSync);
  const { authoredLineCount } = createAuthoredLineCountPort({ preOverlayCounts });
  const restoreOverlay = installCompiledScenarioOverlay(compiled);
  return { restoreOverlay, authoredLineCount };
}

export async function runBridge(argv, { env = process.env, stdout = process.stdout, stderr = process.stderr } = {}) {
  const { restoreOverlay, authoredLineCount } = loadCompiledScenarioOverlay(env);
  try {
    return await runBridgeInner(argv, { env, stdout, stderr, authoredLineCount });
  } finally {
    restoreOverlay();
  }
}

async function runBridgeInner(argv, { env = process.env, stdout = process.stdout, stderr = process.stderr, authoredLineCount = null } = {}) {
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
  const validateOpt = (flag, val, { isEffort = false } = {}) => {
    if (val === undefined) return null;
    if (!isSafeRequestedSetting(val, { isEffort })) {
      stderr.write(isEffort
        ? `${flag} must be a safe compiler effort identifier (no leading "-", whitespace, or control characters).\n`
        : `${flag} must be a safe compiler model identifier (no leading "-", whitespace, control characters, paths, or secrets).\n`);
      return false;
    }
    return normalizeRequestedSetting(val, { isEffort });
  };
  const requestedModel = validateOpt('--model', options.model);
  if (requestedModel === false) return EXIT.usage;
  const requestedEffort = validateOpt('--effort', options.effort, { isEffort: true });
  if (requestedEffort === false) return EXIT.usage;
  const strictCompiler = Boolean(options['strict-compiler']);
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
  let lastCompiler = null;
  let lastArtifactDigest = null;
  const host = await createClientJitHost({
    root, stateDir, workspace, projectId, provider, runtime, env,
    model: requestedModel,
    effort: requestedEffort,
    strictCompiler,
    trackCompiler: command === 'compile',
    onEvent: event => {
      if (event.event === 'generate' && event.compiler) {
        lastCompiler = event.compiler;
        lastArtifactDigest = event.artifact_digest ?? null;
      }
      notice = rejection(event) ?? notice;
    },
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
        lastCompiler = null;
        lastArtifactDigest = null;
        const preflightSetting = validateCompilerSettings(provider, { model: requestedModel, effort: requestedEffort });
        if (!preflightSetting.ok) {
          const compiler = evaluateCompilerReceipt({
            provider,
            requested_model: requestedModel,
            requested_effort: requestedEffort,
            strict: strictCompiler,
            run_kind: 'unsupported',
          });
          results.push({
            path: row.path, operation: row.operation, status: 'unsupported', compiler,
            reason: preflightSetting.reason,
            error: { code: compiler.error_code, message: preflightSetting.reason },
          });
          continue;
        }
        const emitReuse = () => {
          const readyRec = host.cache.readyRecord(workspace, spec.target);
          const compiler = evaluateCompilerReceipt({
            provider,
            requested_model: requestedModel,
            requested_effort: requestedEffort,
            strict: strictCompiler,
            run_kind: 'reused',
            provenance: readyRec?.provenance ?? null,
          });
          if (!compiler.accepted) {
            const msg = compiler.error_code === 'compiler_mismatch'
              ? `Cached artifact compiler mismatch: requested model=${compiler.requested_model ?? 'default'} effort=${compiler.requested_effort ?? 'default'}, cached artifact observed model=${compiler.observed_model} effort=${compiler.observed_effort}.`
              : `Cached artifact compiler provenance is unverified (observed model=${compiler.observed_model} effort=${compiler.observed_effort}).`;
            results.push({
              path: row.path, operation: row.operation, status: 'rejected', compiler,
              reason: msg, error: { code: compiler.error_code, message: msg },
            });
          } else {
            results.push({ path: row.path, operation: row.operation, status: 'ready', compiler });
          }
        };
        const cachedBefore = !options.force && await host.ready(spec);
        if (cachedBefore) {
          emitReuse();
          continue;
        }
        const outcome = await host.compileTarget(spec);
        const readyAfter = outcome.status === 'ready' ? host.cache.readyRecord(workspace, spec.target) : null;
        // If inventory returned ready without invoking our generator (e.g. concurrent claim winner)
        // or a different artifact digest won, report reused with that artifact's stored provenance
        // and never overwrite it with "unknown".
        if (outcome.status === 'ready' && (!lastCompiler || !lastArtifactDigest || readyAfter?.artifact_digest !== lastArtifactDigest)) {
          emitReuse();
          continue;
        }
        let compiler = lastCompiler;
        if (!compiler) {
          compiler = evaluateCompilerReceipt({
            provider,
            requested_model: requestedModel,
            requested_effort: requestedEffort,
            strict: strictCompiler,
            run_kind: 'failed',
            observed_model: COMPILER_UNKNOWN,
            observed_effort: COMPILER_UNKNOWN,
          });
        } else if (outcome.status !== 'ready' && compiler.outcome === 'generated' && compiler.accepted) {
          compiler = evaluateCompilerReceipt({
            provider: compiler.provider,
            requested_model: requestedModel,
            requested_effort: requestedEffort,
            strict: strictCompiler,
            run_kind: 'failed',
            observed_model: compiler.observed_model,
            observed_effort: compiler.observed_effort,
          });
        }
        const itemStatus = compiler.outcome === 'unsupported' ? 'unsupported' : outcome.status;
        results.push({
          path: row.path, operation: row.operation, status: itemStatus, compiler,
          ...(notice && itemStatus !== 'ready' ? { reason: notice.message, error: notice } : {}),
        });
      }
      const counters = host.cache.counters(workspace);
      const compiledAll = results.every(item => item.status === 'ready' || item.status === 'no-vectors');
      const compiler_request = {
        provider,
        requested_model: requestedModel,
        requested_effort: requestedEffort,
        strict: strictCompiler,
      };
      return emit(compiledAll ? EXIT.ok : EXIT.failed, {
        ok: compiledAll, workspace, provider, strict_compiler: strictCompiler, compiler_request,
        results, ai_generations: counters.ai_generations ?? 0,
      }, results.map(item => item.path + '#' + item.operation + ': ' + item.status +
        (item.compiler ? ` [${item.compiler.outcome}; model=${item.compiler.observed_model}, effort=${item.compiler.observed_effort}]` : '') +
        (item.error ? ' (' + item.error.message + ')' : '')).join('\n') || 'No prompt operations found.');
    }

    const stories = [...operands, ...(options.story ? [options.story] : [])];
    if (mode === 'hosted') {
      const report = await hostedCheck(host, { root, stories, env, stateDir, origin, token, stderr, authoredLineCount });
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
    }, rows.map(row => row.test_path + ': ' + row.state
      + (row.reason ? ' (' + row.reason + (row.error?.message ? ': ' + row.error.message : '') + ')' : '')).join('\n') +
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
