// Test fixture for #4138: a local dispatcher that routes one hybrid scenario between local JIT
// artifacts and the pinned code executor of runtime-jit/hybrid-host.mjs. Production routing belongs
// to the Runtime Client dispatcher (pdd.door.v2), with prompts on hosted Prompt Runtime. This file
// only lets the tests drive the executor and the bindings end to end.

import { DEFAULT_LIMITS } from '../../runtime-jit/hybrid-host.mjs';
import { fault } from '../../runtime-jit/module-host.mjs';

/**
 * Routes calls in one scenario. The root must be a migrated candidate and runs as a prompt only: an
 * unavailable candidate never falls back to the original code. Nested calls must be declared by
 * their caller. `prompts.run({ path, operation, input, capabilities, signal })` runs a local JIT
 * artifact; the dispatcher gives it `invokePrompt` and `invokeEffect` for its own calls.
 */
export function createHybridDispatcher({ hybrid, scenario, prompts, limits: given = {} }) {
  const limits = { ...DEFAULT_LIMITS, ...given };
  const candidates = new Map(hybrid.operations.map(op => [`${op.path}#${op.operation}`, op]));
  const log = [];
  let next = 0;

  async function runPrompt(key, path, operation, input, depth, parent, signal, candidate) {
    const call_id = 'call-' + (++next);
    const entry = { call_id, parent, depth, path, operation, route: 'local-jit', ...(candidate ? { candidate: true } : {}) };
    log.push(entry);
    const op = candidates.get(key);
    if (op?.blocked) return done(entry, fault('refused', op.blocked[0], `${key} is blocked: ${op.blocked.join(', ')}.`));
    if (!prompts?.has(path, operation)) {
      return done(entry, fault(candidate ? 'refused' : 'unavailable', candidate ? 'candidate-unavailable' : 'prompt-unavailable',
        `${key} has no local artifact. ${candidate ? 'A migrated candidate never falls back to its original code.' : ''}`.trim()));
    }
    const declared = op?.dependencies ?? {};
    entry.grants = Object.values(op?.declared_resources ?? {}).map(item => ({ resource: item.resource, grants: item.grants }));
    const capabilities = {
      invokePrompt: (childPath, childOperation, args) => invoke(childPath, childOperation, args, { declared, depth: depth + 1, parent: call_id, signal }),
      invokeEffect: async () => fault('refused', 'undeclared-effect', 'Prompt operations reach resources only through declared code routes here.'),
    };
    const outcome = await prompts.run({ path, operation, input, capabilities, signal });
    return done(entry, outcome);
  }

  function done(entry, outcome) {
    entry.status = outcome.status;
    if (outcome.error?.code) entry.code = outcome.error.code;
    return outcome;
  }

  async function invoke(path, operation, input, { declared, depth, parent, signal }) {
    const key = `${path}#${operation}`;
    if (depth > limits.maxDepth) return logged(path, operation, depth, parent, fault('refused', 'depth-limit', 'The call is nested too deeply.'));
    const dep = declared[key];
    if (!dep) return logged(path, operation, depth, parent, fault('refused', 'undeclared-call', `${key} is not a declared dependency of its caller.`));
    if (dep.route === 'prompt') return runPrompt(key, path, operation, input, depth, parent, signal, Boolean(dep.candidate));
    // The original code of a module being migrated never answers for its own replacement.
    if (hybrid.operations.some(op => op.module === path)) {
      return logged(path, operation, depth, parent, fault('refused', 'self-validation', `${path} is being migrated, so its original code cannot stand in.`));
    }
    const { outcome, evidence } = await scenario.call({ path, operation, input, call_id: 'call-' + (++next), depth, signal });
    const route = hybrid.routes[key];
    log.push({ call_id: evidence.call_id, parent, depth, path, operation, route: 'code', status: outcome.status,
      ...(outcome.error?.code ? { code: outcome.error.code } : {}), evidence_key: evidence.evidence_key, isolation: evidence.isolation,
      grants: (route?.resources ?? []).map(name => ({ resource: name, grants: hybrid.resources.find(item => item.resource === name)?.grants ?? [] })) });
    return outcome;
  }

  function logged(path, operation, depth, parent, outcome) {
    log.push({ call_id: 'call-' + (++next), parent, depth, path, operation, route: 'none', status: outcome.status, code: outcome.error.code });
    return outcome;
  }

  return {
    log,
    // Run one root step: a migrated candidate, as a prompt.
    async run({ path, operation, input, signal }) {
      const key = `${path}#${operation}`;
      if (!candidates.has(key)) return logged(path, operation, 0, null, fault('refused', 'not-a-candidate', `${key} is not migrated in this batch.`));
      return runPrompt(key, path, operation, input, 0, null, signal, true);
    },
  };
}

/** Prompts backed by local sim-ast artifacts, run with the PDD module host. */
export function artifactPrompts({ moduleHost, artifacts, limits }) {
  return {
    has: (path, operation) => Object.hasOwn(artifacts, `${path}#${operation}`),
    run: ({ path, operation, input, capabilities, signal }) => moduleHost.execute({
      bytes: artifacts[`${path}#${operation}`], target: { path, operation }, input, capabilities, limits, signal,
    }),
  };
}

