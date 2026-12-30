// Prompt: prompts/cli/runtime-seam.prompt.md

import { spawn } from 'node:child_process';
import { existsSync } from 'node:fs';
import { createInterface } from 'node:readline';
import { isDeepStrictEqual } from 'node:util';

export const HOST_EXEC_REAL_ARG = '__pdd-host-exec-real';
const HOST_EXEC_VERSION = 'pdd.host-exec-real.v1';

function normalizeClock(raw) {
  if (raw === undefined || raw === null) return undefined;
  if (typeof raw === 'string' && raw.trim()) return raw.trim();
  if (raw instanceof Date && Number.isFinite(raw.getTime())) return raw.toISOString();
  if (typeof raw === 'number' && Number.isFinite(raw)) {
    const ms = raw > 1e12 ? raw : raw * 1000;
    return new Date(ms).toISOString();
  }
  return undefined;
}

function extractCallDescriptor(call) {
  if (!call || typeof call !== 'object') return null;
  const prompt = typeof call.target?.path === 'string' && call.target.path
    ? call.target.path
    : typeof call.prompt === 'string' && call.prompt
      ? call.prompt
      : null;
  const op = typeof call.target?.operation === 'string' && call.target.operation
    ? call.target.operation
    : typeof call.op === 'string' && call.op
      ? call.op
      : typeof call.operation === 'string' && call.operation
        ? call.operation
        : null;
  if (!prompt || !op) return null;
  return {
    prompt,
    op,
    input: call.input !== undefined ? call.input : {},
  };
}

function buildWorldDelta(worldView, hostWorld) {
  if (
    !worldView
    || typeof worldView !== 'object'
    || typeof worldView.transaction_id !== 'string'
    || typeof worldView.view_revision !== 'string'
    || !worldView.fields
    || typeof worldView.fields !== 'object'
    || !hostWorld
    || typeof hostWorld !== 'object'
  ) {
    return undefined;
  }
  const writes = [];
  const reads = {};
  const hostValues = hostWorld.values && typeof hostWorld.values === 'object' ? hostWorld.values : {};
  for (const [field, beforeVal] of Object.entries(worldView.fields)) {
    if (worldView.field_versions && Object.hasOwn(worldView.field_versions, field)) {
      reads[field] = worldView.field_versions[field];
    }
    const hasTop = Object.hasOwn(hostWorld, field);
    const hasVal = Object.hasOwn(hostValues, field);
    if (!hasTop && !hasVal) continue;
    const afterVal = hasVal ? hostValues[field] : hostWorld[field];
    if (!isDeepStrictEqual(beforeVal, afterVal)) {
      writes.push({ kind: 'set', field, value: afterVal });
    }
  }
  if (writes.length === 0) return undefined;
  return {
    transaction_id: worldView.transaction_id,
    view_revision: worldView.view_revision,
    reads,
    writes,
  };
}

function formatHostOutcome(frame, worldView) {
  const status = frame?.status;
  if (status === 'returned') {
    const worldDelta = buildWorldDelta(worldView, frame.world);
    return {
      status: 'returned',
      result: frame.result ?? null,
      receipt: { executor_version: 'pdd-host-v2' },
      ...(worldDelta ? { world_delta: worldDelta } : {}),
      ...(frame.transaction !== undefined ? { transaction: frame.transaction } : {}),
      ...(frame.world !== undefined ? { world: frame.world } : {}),
      ...(frame.recording !== undefined && frame.recording !== null ? { recording: frame.recording } : {}),
    };
  }
  if (status === 'domain-error') {
    const err = frame.error && typeof frame.error === 'object'
      ? {
        code: String(frame.error.code ?? 'domain-error'),
        ...(typeof frame.error.message === 'string' ? { message: frame.error.message } : {}),
        ...(frame.error.details !== undefined ? { details: frame.error.details } : {}),
      }
      : { code: String(frame.error ?? 'domain-error') };
    const worldDelta = buildWorldDelta(worldView, frame.world);
    return {
      status: 'domain-error',
      error: err,
      receipt: { executor_version: 'pdd-host-v2' },
      ...(worldDelta ? { world_delta: worldDelta } : {}),
      ...(frame.transaction !== undefined ? { transaction: frame.transaction } : {}),
      ...(frame.world !== undefined ? { world: frame.world } : {}),
      ...(frame.recording !== undefined && frame.recording !== null ? { recording: frame.recording } : {}),
    };
  }
  const errCode = typeof frame?.error?.code === 'string' ? frame.error.code : 'host-exec-failed';
  const errReason = typeof frame?.error?.reason === 'string'
    ? frame.error.reason
    : typeof frame?.error?.message === 'string'
      ? frame.error.message
      : errCode;
  if (status === 'refused' || status === 'cancelled' || status === 'unavailable') {
    return {
      status,
      error: { code: errCode, reason: errReason },
      receipt: { executor_version: 'pdd-host-v2' },
    };
  }
  return {
    status: 'unknown',
    error: { code: errCode, reason: errReason },
    receipt: { executor_version: 'pdd-host-v2' },
  };
}

/**
 * Creates an `executeReal({ call, capabilities, identity, signal })` function backed by
 * PDD's single shared Rust Host (`pdd __pdd-host-exec-real`), supporting Door `setup` frames,
 * `sql.local_query` (including scoped SQL transactions), multi-language Doors, and nested
 * prompt invocations routed back through `capabilities.invokePrompt`.
 */
export function createHostExecuteReal({
  realCode,
  hostExecutable,
  allowUnverified = false,
  env = process.env,
  localTestMode = true,
  databases = undefined,
  actions = undefined,
  statements = undefined,
  errors = undefined,
  invokes = undefined,
} = {}) {
  const exe = typeof hostExecutable === 'string' && hostExecutable.trim() ? hostExecutable.trim() : null;
  let child = null;
  let lineQueue = [];
  let lineWaiters = [];
  let closed = false;
  let exitReason = null;
  let serial = Promise.resolve();

  function rejectWaiters(reason) {
    exitReason = reason;
    const pending = lineWaiters;
    lineWaiters = [];
    for (const waiter of pending) {
      waiter.reject(new Error(reason));
    }
  }

  function teardownChild(kill = true) {
    const proc = child;
    child = null;
    lineQueue = [];
    if (!proc) return;
    try {
      proc.stdin?.end();
    } catch { /* ignore */ }
    if (kill && !proc.killed && proc.exitCode === null) {
      try {
        proc.kill('SIGTERM');
      } catch { /* ignore */ }
    }
  }

  function ensureProcess() {
    if (closed) {
      throw new Error('host-exec-closed');
    }
    if (child && child.exitCode === null && !child.killed) {
      return child;
    }
    if (!exe || !existsSync(exe)) {
      throw new Error('host-executable-unavailable');
    }
    exitReason = null;
    lineQueue = [];
    lineWaiters = [];
    const proc = spawn(exe, [HOST_EXEC_REAL_ARG], {
      stdio: ['pipe', 'pipe', 'pipe'],
      env: { ...env },
    });
    proc.stderr?.resume();
    if (typeof proc.unref === 'function') {
      // Do not keep Node alive if caller forgets to call close().
      proc.unref();
    }
    const rl = createInterface({ input: proc.stdout, crlfDelay: Infinity });
    rl.on('line', line => {
      if (lineWaiters.length > 0) {
        const waiter = lineWaiters.shift();
        waiter.resolve(line);
      } else {
        lineQueue.push(line);
      }
    });
    rl.on('close', () => {
      rejectWaiters('host-exec-eof');
    });
    proc.on('error', err => {
      if (child === proc) child = null;
      rejectWaiters(err?.message || 'host-exec-spawn-error');
    });
    proc.on('exit', code => {
      if (child === proc) child = null;
      rejectWaiters(`host-exec-exit-${code ?? 'signal'}`);
    });
    child = proc;
    return proc;
  }

  function nextLine(signal) {
    if (lineQueue.length > 0) {
      return Promise.resolve(lineQueue.shift());
    }
    if (exitReason) {
      return Promise.reject(new Error(exitReason));
    }
    return new Promise((resolve, reject) => {
      if (signal?.aborted) {
        reject(new Error('host-exec-aborted'));
        return;
      }
      const waiter = { resolve: null, reject: null };
      const onAbort = () => {
        const idx = lineWaiters.indexOf(waiter);
        if (idx >= 0) lineWaiters.splice(idx, 1);
        reject(new Error('host-exec-aborted'));
      };
      waiter.resolve = value => {
        signal?.removeEventListener('abort', onAbort);
        resolve(value);
      };
      waiter.reject = err => {
        signal?.removeEventListener('abort', onAbort);
        reject(err);
      };
      signal?.addEventListener('abort', onAbort, { once: true });
      lineWaiters.push(waiter);
    });
  }

  function writeLine(proc, frame) {
    return new Promise((resolve, reject) => {
      const payload = `${JSON.stringify(frame)}\n`;
      proc.stdin.write(payload, 'utf8', err => (err ? reject(err) : resolve()));
    });
  }

  async function runOne({ call, capabilities, identity, signal, comparisonOnly = false } = {}) {
    if (signal?.aborted) {
      return {
        status: 'cancelled',
        error: { code: 'cancelled', reason: 'Execution cancelled.' },
        receipt: { executor_version: 'pdd-host-v2' },
      };
    }
    const effectiveHandoff = identity && typeof identity === 'object' && identity.units
      ? identity
      : realCode;
    if (!effectiveHandoff || typeof effectiveHandoff !== 'object' || !effectiveHandoff.commit || !effectiveHandoff.worktree || !effectiveHandoff.units) {
      return {
        status: 'refused',
        error: { code: 'real-code-identity', reason: 'Missing or invalid RealCodeHandoff.' },
        receipt: { executor_version: 'pdd-host-v2' },
      };
    }
    const desc = extractCallDescriptor(call);
    if (!desc) {
      return {
        status: 'refused',
        error: { code: 'host-exec-invalid-call', reason: 'Missing prompt or operation on call.' },
        receipt: { executor_version: 'pdd-host-v2' },
      };
    }
    let worldView = call?.world_view;
    if (!worldView && typeof capabilities?.world === 'function') {
      try {
        worldView = capabilities.world();
      } catch {
        worldView = undefined;
      }
    }
    const worldSnapshot = worldView && typeof worldView === 'object' && worldView.fields && typeof worldView.fields === 'object'
      ? { values: worldView.fields }
      : (call?.world && typeof call.world === 'object' ? call.world : undefined);
    let clock;
    if (typeof capabilities?.clock === 'function') {
      try {
        clock = normalizeClock(capabilities.clock());
      } catch {
        clock = undefined;
      }
    }

    let proc;
    try {
      proc = ensureProcess();
    } catch (err) {
      return {
        status: 'unavailable',
        error: { code: String(err?.message || 'host-executable-unavailable'), reason: 'PDD shared Host executable is unavailable.' },
        receipt: { executor_version: 'pdd-host-v2' },
      };
    }

    const requestFrame = {
      v: HOST_EXEC_VERSION,
      type: 'exec',
      handoff: effectiveHandoff,
      allow_unverified: Boolean(allowUnverified),
      call: desc,
      ...(worldSnapshot !== undefined ? { world: worldSnapshot } : {}),
      ...(clock !== undefined ? { clock } : {}),
      local_test_mode: Boolean(localTestMode),
      comparison_only: Boolean(comparisonOnly),
      ...(databases ? { databases } : {}),
      ...(Array.isArray(actions) ? { actions } : {}),
      ...(statements ? { statements } : {}),
      ...(Array.isArray(errors) ? { errors } : {}),
      ...(Array.isArray(invokes) ? { invokes } : {}),
    };

    try {
      await writeLine(proc, requestFrame);
      while (true) {
        const raw = await nextLine(signal);
        let frame;
        try {
          frame = JSON.parse(raw);
        } catch {
          teardownChild(true);
          return {
            status: 'unknown',
            error: { code: 'host-exec-invalid-frame', reason: 'Malformed frame from PDD shared Host.' },
            receipt: { executor_version: 'pdd-host-v2' },
          };
        }
        if (frame?.type === 'done') {
          return formatHostOutcome(frame, worldView);
        }
        if (frame?.type === 'invoke') {
          let outcome;
          try {
            if (typeof capabilities?.invokePrompt === 'function') {
              outcome = await capabilities.invokePrompt(frame.prompt, frame.op, frame.input);
            } else if (typeof capabilities?.invokeDependency === 'function') {
              outcome = await capabilities.invokeDependency(frame.op, frame.input);
            } else {
              outcome = {
                status: 'refused',
                error: { code: 'door-invoke-denied', reason: 'No nested prompt invoke capability available.' },
              };
            }
          } catch (err) {
            outcome = {
              status: 'unknown',
              error: { code: 'nested-invoke-unresolved', reason: String(err?.message || err) },
            };
          }
          await writeLine(proc, {
            type: 'invoke_reply',
            id: frame.id,
            outcome: outcome && typeof outcome === 'object' ? outcome : { status: 'unknown' },
          });
          continue;
        }
        teardownChild(true);
        return {
          status: 'unknown',
          error: { code: 'host-exec-invalid-frame', reason: 'Unexpected frame type from PDD shared Host.' },
          receipt: { executor_version: 'pdd-host-v2' },
        };
      }
    } catch (err) {
      teardownChild(true);
      if (signal?.aborted || err?.message === 'host-exec-aborted') {
        return {
          status: 'cancelled',
          error: { code: 'cancelled', reason: 'Execution cancelled.' },
          receipt: { executor_version: 'pdd-host-v2' },
        };
      }
      return {
        status: 'unknown',
        error: { code: 'host-exec-failed', reason: String(err?.message || err) },
        receipt: { executor_version: 'pdd-host-v2' },
      };
    }
  }

  function executeReal(args) {
    const task = serial.then(() => runOne(args));
    serial = task.catch(() => {});
    return task;
  }

  executeReal.host = 'pdd-shared-host';
  executeReal.close = async () => {
    closed = true;
    const proc = child;
    if (proc && proc.exitCode === null && !proc.killed) {
      try {
        await writeLine(proc, { type: 'close' });
      } catch { /* ignore */ }
    }
    teardownChild(true);
  };

  return executeReal;
}
