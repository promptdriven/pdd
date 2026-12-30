// Prompt: prompts/cli/runtime-seam.prompt.md

import { spawnSync } from 'node:child_process';
import {
  closeSync,
  constants as fsConstants,
  fstatSync,
  lstatSync,
  openSync,
  readFileSync,
  realpathSync,
  writeFileSync,
} from 'node:fs';
import { dirname, join } from 'node:path';
import { pathToFileURL } from 'node:url';
import { buildHostPorts, resolveRuntimeClientLocation } from './runtime-runner.mjs';

const MAX_SAFE_JSON_BYTES = 2 * 1024 * 1024;
const SHELL_OBSERVE_TIMEOUT_MS = 5_000;
const JIT_SHELL_OBSERVE_ARG = '__pdd-jit-shell-observe';
const SAFE_ID_RE = /^[A-Za-z0-9._-]{1,128}$/;

function writeSafeMarkerFile(filePath, content) {
  if (typeof filePath !== 'string' || filePath.length === 0) return;
  try {
    const lst = lstatSync(filePath);
    if (lst.isSymbolicLink() || !lst.isFile() || lst.nlink !== 1) return;
    const flags = fsConstants.O_WRONLY | fsConstants.O_TRUNC | (fsConstants.O_NOFOLLOW ?? 0);
    const fd = openSync(filePath, flags);
    try {
      const fst = fstatSync(fd);
      if (!fst.isFile() || fst.nlink !== 1) return;
      writeFileSync(fd, content, 'utf8');
    } finally {
      closeSync(fd);
    }
  } catch {
    // Fail-open: marker update must never interrupt interactive command completion.
  }
}

function readSafeJsonFile(filePath) {
  if (typeof filePath !== 'string' || filePath.length === 0) return null;
  try {
    const lst = lstatSync(filePath);
    if (lst.isSymbolicLink() || !lst.isFile() || lst.nlink !== 1 || lst.size > MAX_SAFE_JSON_BYTES) {
      return null;
    }
    const flags = fsConstants.O_RDONLY | (fsConstants.O_NOFOLLOW ?? 0);
    const fd = openSync(filePath, flags);
    try {
      const fst = fstatSync(fd);
      if (!fst.isFile() || fst.nlink !== 1 || fst.size > MAX_SAFE_JSON_BYTES) {
        return null;
      }
      const raw = readFileSync(fd, 'utf8');
      const parsed = JSON.parse(raw);
      return parsed && typeof parsed === 'object' && !Array.isArray(parsed) ? parsed : null;
    } finally {
      closeSync(fd);
    }
  } catch {
    return null;
  }
}

function lastRecordPathForDescriptor(descriptorPath, descriptor) {
  if (!descriptor || typeof descriptor !== 'object') return null;
  if (descriptor.directProgram === true) {
    return typeof descriptor.programDir === 'string' && descriptor.programDir.length > 0
      ? join(descriptor.programDir, 'last.json')
      : null;
  }
  if (typeof descriptor.sessionId === 'string' && descriptor.sessionId.length > 0) {
    return join(dirname(descriptorPath), `${descriptor.sessionId}.last.json`);
  }
  return null;
}

export function readPreShimCallState(descriptorPath) {
  const descriptor = readSafeJsonFile(descriptorPath);
  const lastPath = lastRecordPathForDescriptor(descriptorPath, descriptor);
  const priorLast = lastPath ? readSafeJsonFile(lastPath) : null;
  return {
    priorLastId: typeof priorLast?.id === 'string' && priorLast.id.length > 0 ? priorLast.id : null,
    priorInvocationId: typeof priorLast?.invocationId === 'string' && priorLast.invocationId.length > 0
      ? priorLast.invocationId
      : null,
  };
}

export function extractExecutedOwners(descriptor, receipt, pinnedRevisions) {
  if (!pinnedRevisions || typeof pinnedRevisions !== 'object' || Array.isArray(pinnedRevisions)) {
    return {};
  }
  const candidates = new Set();
  if (typeof descriptor?.prompt === 'string' && descriptor.prompt.endsWith('.prompt.md')) {
    candidates.add(descriptor.prompt);
  }
  const callChain = receipt?.result?.report?.call_chain;
  if (Array.isArray(callChain)) {
    for (const entry of callChain) {
      if (!entry || typeof entry !== 'object') continue;
      if (
        entry.replayed === true
        || entry.route === 'local'
        || entry.engine === 'local'
        || entry.engine === 'local code'
      ) {
        continue;
      }
      const promptPath = entry.prompt ?? entry.entry_path ?? entry.path;
      if (typeof promptPath === 'string' && promptPath.endsWith('.prompt.md')) {
        candidates.add(promptPath);
      }
    }
  }
  const owners = {};
  for (const owner of candidates) {
    if (Object.hasOwn(pinnedRevisions, owner)) {
      const rev = pinnedRevisions[owner];
      if (typeof rev === 'string' && rev.length > 0) {
        owners[owner] = rev;
      }
    }
  }
  return owners;
}

export function buildShellCommandObservation({
  descriptorPath,
  exitCode,
  env = process.env,
  preState = null,
  observedRequestIds = [],
}) {
  if (exitCode !== 0) return null;
  if (!env || env.PDD_JIT_SHELL_DISABLED === '1' || env.PDD_JIT_VERIFY === '1') return null;

  const ctxPath = typeof env.PDD_JIT_SHELL_CONTEXT === 'string' ? env.PDD_JIT_SHELL_CONTEXT.trim() : '';
  if (!ctxPath) return null;
  const ctx = readSafeJsonFile(ctxPath);
  if (
    !ctx
    || ctx.enabled !== true
    || typeof ctx.host_executable !== 'string'
    || ctx.host_executable.trim().length === 0
    || typeof ctx.root !== 'string'
    || ctx.root.trim().length === 0
  ) {
    return null;
  }

  const descriptor = readSafeJsonFile(descriptorPath);
  if (
    !descriptor
    || descriptor.version !== 1
    || typeof descriptor.root !== 'string'
    || typeof descriptor.prompt !== 'string'
    || typeof descriptor.stateDir !== 'string'
    || descriptor.stateDir.length === 0
    || typeof descriptor.sessionId !== 'string'
    || !SAFE_ID_RE.test(descriptor.sessionId)
  ) {
    return null;
  }

  let canonDescRoot;
  let canonCtxRoot;
  try {
    canonDescRoot = realpathSync(descriptor.root);
    canonCtxRoot = realpathSync(ctx.root);
  } catch {
    return null;
  }
  if (canonDescRoot !== canonCtxRoot) return null;

  const lastPath = lastRecordPathForDescriptor(descriptorPath, descriptor);
  const last = lastPath ? readSafeJsonFile(lastPath) : null;
  if (!last || last.state !== 'confirmed' || typeof last.id !== 'string' || !SAFE_ID_RE.test(last.id)) {
    return null;
  }
  const callId = last.id;
  if (preState && preState.priorLastId && callId === preState.priorLastId) {
    return null;
  }
  if (descriptor.directProgram !== true) {
    if (!Array.isArray(observedRequestIds) || !observedRequestIds.includes(callId)) {
      return null;
    }
    if (
      preState
      && preState.priorInvocationId
      && typeof last.invocationId === 'string'
      && last.invocationId === preState.priorInvocationId
    ) {
      return null;
    }
  }

  const callsDir = join(descriptor.stateDir, 'calls');
  const receipt = readSafeJsonFile(join(callsDir, `${callId}.json`));
  if (
    !receipt
    || receipt.id !== callId
    || receipt.command !== 'call'
    || receipt.state !== 'passed'
    || !receipt.result
    || typeof receipt.result !== 'object'
    || !receipt.result.program_result
    || typeof receipt.result.program_result !== 'object'
  ) {
    return null;
  }
  const receiptExit = receipt.result.program_result.exit_code;
  if (receiptExit !== 0 && receiptExit !== '[secret]') {
    return null;
  }
  if (receipt.replayed === true || receipt.result.report?.replayed === true) {
    return null;
  }

  const meta = readSafeJsonFile(join(callsDir, `${callId}.meta.json`));
  if (meta) {
    if (meta.id !== callId || meta.session_id !== descriptor.sessionId) {
      return null;
    }
    if (typeof meta.root === 'string' && meta.root.length > 0) {
      try {
        if (realpathSync(meta.root) !== canonDescRoot) return null;
      } catch {
        return null;
      }
    }
  }

  const owners = extractExecutedOwners(descriptor, receipt, ctx.revisions);
  if (Object.keys(owners).length === 0) {
    return null;
  }

  const rawActionId = receipt.result.report?.action_id;
  const actionId = typeof rawActionId === 'string' && rawActionId.trim().length > 0
    ? rawActionId.trim()
    : null;
  const runId = actionId
    ? `shell:${descriptor.sessionId}:action:${actionId}`
    : `shell:${descriptor.sessionId}:call:${callId}`;

  return {
    hostExecutable: ctx.host_executable.trim(),
    root: canonCtxRoot,
    doorMarkerPath: typeof ctx.door_marker_path === 'string' && ctx.door_marker_path.trim().length > 0
      ? ctx.door_marker_path.trim()
      : null,
    payload: {
      root: canonCtxRoot,
      run_id: runId,
      owners,
      interactive: ctx.interactive === true,
      model: typeof ctx.model === 'string' && ctx.model.length > 0 ? ctx.model : null,
      effort: typeof ctx.effort === 'string' && ctx.effort.length > 0 ? ctx.effort : null,
    },
  };
}

export function reportCompletedShellCommand(observation, env = process.env, spawnSyncFn = spawnSync) {
  if (!observation) return false;
  if (observation.doorMarkerPath) {
    writeSafeMarkerFile(observation.doorMarkerPath, 'shell-command\n');
  }
  const observeEnv = { ...env };
  delete observeEnv.PDD_JIT_SHELL_CONTEXT;
  delete observeEnv.PDD_JIT_SHELL_DISABLED;
  try {
    const res = spawnSyncFn(observation.hostExecutable, [JIT_SHELL_OBSERVE_ARG], {
      cwd: observation.root,
      env: observeEnv,
      input: JSON.stringify(observation.payload),
      stdio: ['pipe', 'ignore', 'ignore'],
      timeout: SHELL_OBSERVE_TIMEOUT_MS,
    });
    return res?.status === 0;
  } catch {
    return false;
  }
}

export async function runShim(descriptorPath, argv = process.argv.slice(2), ports = {}) {
  const env = ports.env ?? process.env;
  const located = resolveRuntimeClientLocation(env);
  if (!located) {
    throw new Error('The @promptdriven/runtime-client package is not installed.');
  }
  const mod = await import(pathToFileURL(join(located.dir, 'src', 'runtime', 'index.mjs')).href);
  const hostPorts = buildHostPorts({ env, activeVersion: located.version, runtimeMod: mod });
  const preState = readPreShimCallState(descriptorPath);
  const observedRequestIds = [];
  const callerOnDoorRequest = typeof ports.onDoorRequest === 'function' ? ports.onDoorRequest : null;
  const onDoorRequest = (id) => {
    if (typeof id === 'string' && id.length > 0) {
      observedRequestIds.push(id);
    }
    if (callerOnDoorRequest) {
      callerOnDoorRequest(id);
    }
  };
  const exitCode = await mod.runShim(descriptorPath, argv, {
    ...hostPorts,
    ...ports,
    onDoorRequest,
  });
  if (exitCode === 0) {
    try {
      const observation = buildShellCommandObservation({
        descriptorPath,
        exitCode,
        env,
        preState,
        observedRequestIds,
      });
      if (observation) {
        reportCompletedShellCommand(
          observation,
          env,
          typeof ports.shellObserveSpawnSync === 'function' ? ports.shellObserveSpawnSync : spawnSync,
        );
      }
    } catch {
      // Fail-open: background JIT bookkeeping must never disrupt or alter a user command exit code.
    }
  }
  return exitCode;
}
