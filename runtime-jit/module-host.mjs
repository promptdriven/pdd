// Prompt: prompts/cli/client-jit-host.prompt.md

import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import { accessSync, constants, mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, isAbsolute, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { isDeepStrictEqual } from 'node:util';

export const SIM_AST_ABI = 'prompt-runtime.sim-ast.v1';
export const VM_VERSION = '1';
export const VM_PATH = fileURLToPath(new URL('./sim-ast-vm.py', import.meta.url));
export const PROVIDERS = Object.freeze(['codex', 'pdd-codex', 'claude', 'pdd-claude']);
export const AUTO_ORDER = Object.freeze(['pdd-codex', 'codex', 'pdd-claude', 'claude']);
export const NO_AGENT_MESSAGE = 'No local coding agent found. Install or log in to codex or claude, or pass --provider.';
export const COMPILER_UNKNOWN = 'unknown';

const CODEX_EFFORTS = Object.freeze(new Set(['none', 'minimal', 'low', 'medium', 'high', 'xhigh']));
const CLAUDE_EFFORTS = Object.freeze(new Set(['low', 'medium', 'high', 'max']));
const MODEL_TOKEN_RE = /^[A-Za-z0-9][A-Za-z0-9._:@/-]{0,127}$/;
const EFFORT_TOKEN_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,63}$/;
const SECRET_LIKE_RE = /^(?:sk-|ghp_|gho_|ghu_|github_pat_|AIza|AKIA|xox[baprs]-|Bearer\b)/i;
const PATH_LIKE_RE = /(?:^\/|\/$|\.\.|\/\/|:\/\/|^[A-Za-z]:[\\/]|\\|\/home\/|\/Users\/|\/tmp\/|\/var\/|\/etc\/)/;
const UNSUPPORTED_SETTING_RE = /(?:unsupported|unknown|invalid|unrecognized|not found|not supported)[^\n]{0,80}(?:model|effort|reasoning)|(?:model|effort|reasoning)[^\n]{0,80}(?:unsupported|unknown|invalid|unrecognized|not found|not supported)/i;
const SAFE_DIAGNOSTIC_RE = /^(?:not logged in(?:\. run [a-z0-9_-]+ login\.?)?|(?:authentication|auth|login)\s+(?:required|failed|expired)\.?|unauthorized\.?|rate limit(?:ed| exceeded)?\.?|quota exceeded\.?|service unavailable\.?|connection (?:refused|reset|timed out)\.?|network error\.?|timed out\.?)$/i;
const CODEX_HEADER_STOP_RE = /^(?:user|assistant|thinking|exec|codex|mcp startup:|tokens used)\b/i;
const CODEX_HEADER_BANNER_RE = /^openai codex\b/i;
const CODEX_HEADER_KV_RE = /^[A-Za-z][A-Za-z0-9 _-]{0,31}\s*:/;

export function sanitizeCompilerToken(raw, { isEffort = false } = {}) {
  if (typeof raw !== 'string') return COMPILER_UNKNOWN;
  const trimmed = raw.trim().replace(/^["']|["']$/g, '');
  if (!trimmed || trimmed.toLowerCase() === COMPILER_UNKNOWN || SECRET_LIKE_RE.test(trimmed) || PATH_LIKE_RE.test(trimmed)) return COMPILER_UNKNOWN;
  if (isEffort) {
    const lower = trimmed.toLowerCase();
    return EFFORT_TOKEN_RE.test(lower) ? lower : COMPILER_UNKNOWN;
  }
  return MODEL_TOKEN_RE.test(trimmed) ? trimmed : COMPILER_UNKNOWN;
}

export function isSafeRequestedSetting(raw, { isEffort = false } = {}) {
  if (typeof raw !== 'string') return false;
  const trimmed = raw.trim();
  if (!trimmed || trimmed !== raw) return false;
  if (trimmed.toLowerCase() === COMPILER_UNKNOWN) return false;
  if (SECRET_LIKE_RE.test(trimmed) || PATH_LIKE_RE.test(trimmed)) return false;
  if (isEffort) return EFFORT_TOKEN_RE.test(trimmed.toLowerCase());
  return MODEL_TOKEN_RE.test(trimmed);
}

export function normalizeRequestedSetting(raw, { isEffort = false } = {}) {
  if (raw === undefined || raw === null || raw === '') return null;
  if (typeof raw !== 'string') return null;
  const cleaned = sanitizeCompilerToken(raw, { isEffort });
  return cleaned === COMPILER_UNKNOWN ? null : cleaned;
}

export function validateCompilerSettings(providerKind, { model = null, effort = null } = {}) {
  if (model !== null && model !== undefined && model !== '' && !isSafeRequestedSetting(model)) {
    return {
      ok: false,
      code: 'invalid_compiler_setting',
      reason: '--model must be a safe compiler model identifier (no leading "-", whitespace, control characters, paths, or secrets).',
    };
  }
  if (effort !== null && effort !== undefined && effort !== '' && !isSafeRequestedSetting(effort, { isEffort: true })) {
    return {
      ok: false,
      code: 'invalid_compiler_setting',
      reason: '--effort must be a safe compiler effort identifier (no leading "-", whitespace, or control characters).',
    };
  }
  const reqModel = normalizeRequestedSetting(model);
  const reqEffort = normalizeRequestedSetting(effort, { isEffort: true });
  if (providerKind === 'builtin' && (reqModel !== null || reqEffort !== null)) {
    return {
      ok: false,
      code: 'unsupported_compiler_setting',
      reason: 'The builtin generator does not support explicit --model or --effort.',
    };
  }
  if (reqEffort !== null) {
    if (providerKind === 'codex' || providerKind === 'pdd-codex') {
      if (!CODEX_EFFORTS.has(reqEffort)) {
        return {
          ok: false,
          code: 'unsupported_compiler_setting',
          reason: `Unsupported reasoning effort "${reqEffort}" for ${providerKind}. Supported: ${[...CODEX_EFFORTS].join(', ')}.`,
        };
      }
    } else if (providerKind === 'claude' || providerKind === 'pdd-claude') {
      if (!CLAUDE_EFFORTS.has(reqEffort)) {
        return {
          ok: false,
          code: 'unsupported_compiler_setting',
          reason: `Unsupported reasoning effort "${reqEffort}" for ${providerKind}. Supported: ${[...CLAUDE_EFFORTS].join(', ')}.`,
        };
      }
    }
  }
  return { ok: true, model: reqModel, effort: reqEffort };
}

export function sanitizeProvenance(raw) {
  if (!raw || typeof raw !== 'object') return null;
  const provider = sanitizeCompilerToken(raw.provider);
  return {
    provider,
    requested_model: normalizeRequestedSetting(raw.requested_model),
    requested_effort: normalizeRequestedSetting(raw.requested_effort, { isEffort: true }),
    observed_model: sanitizeCompilerToken(raw.observed_model),
    observed_effort: sanitizeCompilerToken(raw.observed_effort, { isEffort: true }),
  };
}

export function evaluateCompilerReceipt({
  provider = COMPILER_UNKNOWN,
  requested_model = null,
  requested_effort = null,
  strict = false,
  run_kind = 'generated',
  observed_model = COMPILER_UNKNOWN,
  observed_effort = COMPILER_UNKNOWN,
  provenance = null,
} = {}) {
  const reqModel = normalizeRequestedSetting(requested_model);
  const reqEffort = normalizeRequestedSetting(requested_effort, { isEffort: true });
  const isStrict = Boolean(strict);
  const cleanProvider = sanitizeCompilerToken(provider);

  if (run_kind === 'unsupported') {
    return {
      accepted: false,
      outcome: 'unsupported',
      provider: cleanProvider,
      requested_model: reqModel,
      requested_effort: reqEffort,
      observed_model: sanitizeCompilerToken(observed_model),
      observed_effort: sanitizeCompilerToken(observed_effort, { isEffort: true }),
      verified: false,
      mismatch: false,
      strict: isStrict,
      error_code: 'unsupported_compiler_setting',
    };
  }

  if (run_kind === 'failed') {
    return {
      accepted: false,
      outcome: 'failed',
      provider: cleanProvider,
      requested_model: reqModel,
      requested_effort: reqEffort,
      observed_model: sanitizeCompilerToken(observed_model),
      observed_effort: sanitizeCompilerToken(observed_effort, { isEffort: true }),
      verified: false,
      mismatch: false,
      strict: isStrict,
      error_code: 'compiler_failed',
    };
  }

  const isReused = run_kind === 'reused';
  const artifactProvenance = isReused
    ? (sanitizeProvenance(provenance) ?? {
      provider: COMPILER_UNKNOWN,
      requested_model: null,
      requested_effort: null,
      observed_model: sanitizeCompilerToken(observed_model),
      observed_effort: sanitizeCompilerToken(observed_effort, { isEffort: true }),
    })
    : {
      provider: cleanProvider,
      requested_model: reqModel,
      requested_effort: reqEffort,
      observed_model: sanitizeCompilerToken(observed_model),
      observed_effort: sanitizeCompilerToken(observed_effort, { isEffort: true }),
    };

  const effModel = artifactProvenance.observed_model;
  const effEffort = artifactProvenance.observed_effort;
  const effProvider = artifactProvenance.provider;

  let mismatch = false;
  let unverified = false;

  if (isReused && cleanProvider !== 'auto' && cleanProvider !== COMPILER_UNKNOWN) {
    if (effProvider === COMPILER_UNKNOWN) unverified = true;
    else if (effProvider !== cleanProvider) mismatch = true;
  }
  if (reqModel !== null) {
    if (effModel === COMPILER_UNKNOWN) unverified = true;
    else if (effModel !== reqModel) mismatch = true;
  }
  if (reqEffort !== null) {
    if (effEffort === COMPILER_UNKNOWN) unverified = true;
    else if (effEffort !== reqEffort) mismatch = true;
  }
  if (reqModel === null && reqEffort === null && effModel === COMPILER_UNKNOWN) {
    unverified = true;
  }

  const verified = !mismatch && !unverified;
  const accepted = isStrict ? verified : true;
  const receipt = {
    accepted,
    outcome: isReused ? 'reused' : 'generated',
    provider: effProvider,
    requested_model: reqModel,
    requested_effort: reqEffort,
    observed_model: effModel,
    observed_effort: effEffort,
    verified,
    mismatch,
    strict: isStrict,
    provenance: artifactProvenance,
  };
  if (!accepted) {
    receipt.error_code = mismatch ? 'compiler_mismatch' : 'compiler_unverified';
  }
  return receipt;
}

export function parseProviderMetadata(name, stdout, stderr) {
  let observedModel = COMPILER_UNKNOWN;
  let observedEffort = COMPILER_UNKNOWN;
  let textOutput = typeof stdout === 'string' ? stdout : '';
  let isError = false;
  let errorText = '';

  const isClaude = name === 'claude' || name === 'pdd-claude';
  const isCodex = name === 'codex' || name === 'pdd-codex';

  // 1. Claude CLI `--output-format json` envelope ONLY for claude/pdd-claude.
  // Never retain session/account/path fields, and never guess when multiple models appear in modelUsage.
  if (isClaude && typeof stdout === 'string') {
    const trimmed = stdout.trim();
    if (trimmed.startsWith('{') && trimmed.endsWith('}')) {
      try {
        const doc = JSON.parse(trimmed);
        if (plainObject(doc) && doc.type === 'result') {
          if (typeof doc.result === 'string') textOutput = doc.result;
          if (doc.is_error === true) {
            isError = true;
            errorText = typeof doc.result === 'string' ? doc.result : '';
          }
          if (typeof doc.model === 'string') {
            observedModel = sanitizeCompilerToken(doc.model);
          } else if (plainObject(doc.modelUsage)) {
            const keys = Object.keys(doc.modelUsage);
            if (keys.length === 1) observedModel = sanitizeCompilerToken(keys[0]);
            // Multiple models without an explicit top-level `model` are ambiguous -> stay COMPILER_UNKNOWN.
          }
          const rawEffort = doc.effort ?? doc.reasoning_effort ?? doc.reasoningEffort;
          if (typeof rawEffort === 'string') {
            observedEffort = sanitizeCompilerToken(rawEffort, { isEffort: true });
          }
        }
      } catch { /* non-JSON output */ }
    }
  }

  // 2. Codex leading header block on stderr ONLY for codex/pdd-codex.
  // Require a recognized leading metadata block (banner, separator, or leading key:value pairs) and stop
  // immediately on any unstructured line, section marker, or closing separator so later output cannot spoof values.
  if (isCodex && typeof stderr === 'string' && stderr) {
    const lines = stderr.split(/\r?\n/).slice(0, 25);
    let separatorsSeen = 0;
    let inHeader = false;
    const seenModels = new Set();
    const seenEfforts = new Set();
    for (const line of lines) {
      const trimmed = line.trim();
      if (!trimmed) {
        if (inHeader) break;
        continue;
      }
      if (/^-{4,}$/.test(trimmed)) {
        separatorsSeen += 1;
        if (separatorsSeen >= 2 || seenModels.size > 0 || seenEfforts.size > 0) {
          break;
        }
        inHeader = true;
        continue;
      }
      if (CODEX_HEADER_STOP_RE.test(trimmed)) break;
      if (!inHeader && CODEX_HEADER_BANNER_RE.test(trimmed)) {
        inHeader = true;
        continue;
      }
      if (!CODEX_HEADER_KV_RE.test(trimmed)) {
        break;
      }
      inHeader = true;
      const mModel = /^\s*model\s*:\s*(.+?)\s*$/i.exec(line);
      if (mModel) {
        seenModels.add(sanitizeCompilerToken(mModel[1]));
      }
      const mEffort = /^\s*(?:reasoning[ _-]?effort|effort)\s*:\s*(.+?)\s*$/i.exec(line);
      if (mEffort) {
        seenEfforts.add(sanitizeCompilerToken(mEffort[1], { isEffort: true }));
      }
    }
    if (seenModels.size === 1) observedModel = [...seenModels][0];
    if (seenEfforts.size === 1) observedEffort = [...seenEfforts][0];
  }

  return { textOutput, observed_model: observedModel, observed_effort: observedEffort, isError, errorText };
}

const GENERATOR_FIELDS = Object.freeze([
  'project_id', 'target', 'compiler_id', 'toolchain_id', 'execution_abi', 'platform',
  'prompt', 'sources', 'interfaces', 'declared_ports',
]);
const STATUSES = new Set(['returned', 'domain-error', 'unavailable', 'refused', 'cancelled', 'unknown']);
const RESOURCE_PROFILES = ['simulated-resource', 'live-read', 'live-write'];
const DEFAULTS = Object.freeze({
  artifactBytes: 256 * 1024, timeMs: 5_000, memoryBytes: 64 * 1024 * 1024, outputBytes: 256 * 1024,
  steps: 1_000_000, validateMs: 10_000, providerMs: 300_000, providerBytes: 1024 * 1024,
});
const LINE_BYTES = 8 * 1024 * 1024;

// JSON with exact integers: unsafe integers become BigInt and BigInt serializes as digits.
export function parseJson(text) {
  return JSON.parse(text, (key, value, context) =>
    typeof value === 'number' && Number.isInteger(value) && !Number.isSafeInteger(value) &&
      typeof context?.source === 'string' && /^-?\d+$/.test(context.source) ? BigInt(context.source) : value);
}

export function stringifyJson(value, space) {
  return JSON.stringify(value, (key, item) => typeof item === 'bigint' ? JSON.rawJSON(item.toString()) : item, space);
}

export function findExecutable(name, env = process.env) {
  if (typeof name !== 'string' || !name) return null;
  const candidates = isAbsolute(name) ? [name]
    : name.includes('/') ? [] : String(env.PATH ?? '').split(delimiter).filter(isAbsolute).map(dir => join(dir, name));
  for (const candidate of candidates) {
    try {
      accessSync(candidate, constants.X_OK);
      return candidate;
    } catch { /* keep looking */ }
  }
  return null;
}

// The first local coding agent on PATH, in AUTO_ORDER, or null.
export function detectProvider(env = process.env) {
  return AUTO_ORDER.find(name => findExecutable(name, env)) ?? null;
}

export function fault(status, code, reason) {
  return { status, error: { code, reason } };
}

const plainObject = value => value !== null && typeof value === 'object' &&
  [null, Object.prototype].includes(Object.getPrototypeOf(value));

function positive(value, ceiling) {
  return Number.isSafeInteger(value) && value > 0 ? Math.min(value, ceiling) : ceiling;
}

function normalize(value) {
  if (typeof value === 'bigint') {
    return value >= BigInt(Number.MIN_SAFE_INTEGER) && value <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(value) : value;
  }
  if (Array.isArray(value)) return value.map(normalize);
  if (plainObject(value)) return Object.fromEntries(Object.entries(value).map(([key, item]) => [key, normalize(item)]));
  return value;
}

function closedOutcome(value) {
  if (!plainObject(value) || !STATUSES.has(value.status)) {
    return fault('unknown', 'capability-outcome-malformed', 'A capability returned a malformed outcome.');
  }
  if (value.status === 'returned') {
    return Object.hasOwn(value, 'result') ? value
      : fault('unknown', 'capability-outcome-malformed', 'A capability returned a malformed outcome.');
  }
  return plainObject(value.error) && typeof value.error.code === 'string' ? value
    : fault('unknown', 'capability-outcome-malformed', 'A capability returned a malformed outcome.');
}

function admittedFinal(value) {
  if (!plainObject(value) || !STATUSES.has(value.status) ||
      !Object.keys(value).every(key => ['status', 'result', 'error', 'world_delta'].includes(key))) return false;
  const returned = value.status === 'returned';
  if (returned !== Object.hasOwn(value, 'result') || returned === Object.hasOwn(value, 'error')) return false;
  if (!returned && (!plainObject(value.error) || typeof value.error.code !== 'string')) return false;
  return !Object.hasOwn(value, 'world_delta') ||
    (['returned', 'domain-error'].includes(value.status) && plainObject(value.world_delta));
}

export function decodeArtifact(bytes, limit = DEFAULTS.artifactBytes) {
  try {
    if (!(bytes instanceof Uint8Array) || !bytes.byteLength || bytes.byteLength > limit) return null;
    const artifact = parseJson(Buffer.from(bytes).toString('utf8'));
    return wellFormed(artifact) ? artifact : null;
  } catch {
    return null;
  }
}

function wellFormed(artifact, operation) {
  if (!plainObject(artifact) || artifact.schema_version !== SIM_AST_ABI || artifact.vm_version !== VM_VERSION ||
      artifact.classification !== 'compilable' || typeof artifact.python_source !== 'string' ||
      !plainObject(artifact.operations) || !Object.keys(artifact.operations).length) return false;
  if (!Object.keys(artifact).every(key =>
    ['schema_version', 'vm_version', 'classification', 'operations', 'python_source', 'notes'].includes(key))) return false;
  if (!Object.values(artifact.operations).every(spec => plainObject(spec) && spec.mode === 'ast' &&
    typeof spec.entry_fn === 'string' && /^[A-Za-z_][A-Za-z0-9_]*$/.test(spec.entry_fn))) return false;
  return operation === undefined || Object.hasOwn(artifact.operations, operation);
}

// One canonical byte form so equal programs share one artifact digest.
export function encodeArtifact(artifact, operation, limit = DEFAULTS.artifactBytes) {
  if (!wellFormed(artifact, operation)) return new Uint8Array(0);
  const operations = Object.fromEntries(Object.keys(artifact.operations).sort().map(name =>
    [name, { mode: 'ast', entry_fn: artifact.operations[name].entry_fn }]));
  const bytes = Buffer.from(stringifyJson({
    schema_version: SIM_AST_ABI, vm_version: VM_VERSION, classification: 'compilable', operations,
    python_source: artifact.python_source, ...(typeof artifact.notes === 'string' ? { notes: artifact.notes } : {}),
  }));
  return bytes.byteLength <= limit ? new Uint8Array(bytes) : new Uint8Array(0);
}

export function extractJson(text) {
  const trimmed = String(text ?? '').trim();
  const attempts = [trimmed];
  const fence = /```(?:json)?\s*\n([\s\S]*?)\n```/.exec(trimmed);
  if (fence) attempts.push(fence[1]);
  const start = trimmed.indexOf('{');
  const end = trimmed.lastIndexOf('}');
  if (start >= 0 && end > start) attempts.push(trimmed.slice(start, end + 1));
  for (const attempt of attempts) {
    try {
      const value = parseJson(attempt);
      if (plainObject(value)) return value;
    } catch { /* try the next form */ }
  }
  return null;
}

// The generator sees only the allowlisted generation inputs. Anything else is a caller bug.
export function blindInputs(inputs) {
  if (!plainObject(inputs) || Object.keys(inputs).some(key => !GENERATOR_FIELDS.includes(key))) {
    throw new TypeError('Generator inputs must carry only the allowlisted generation fields');
  }
  if (!plainObject(inputs.target) || typeof inputs.target.operation !== 'string' || typeof inputs.prompt !== 'string') {
    throw new TypeError('Generator inputs need a target operation and prompt text');
  }
  return Object.freeze(structuredClone(inputs));
}

export function lowerFenced(blind) {
  const operation = blind.target.operation;
  const texts = [blind.prompt, ...(blind.sources ?? []).map(source => source.text)];
  for (const text of texts) {
    for (const match of String(text).matchAll(/```sim-ast[ \t]+([^\s`]+)[^\n]*\n([\s\S]*?)```/g)) {
      if (match[1] !== operation) continue;
      const source = match[2];
      const names = [...source.matchAll(/^def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)].map(item => item[1]);
      if (!names.length) return null;
      return {
        schema_version: SIM_AST_ABI, vm_version: VM_VERSION, classification: 'compilable',
        operations: { [operation]: { mode: 'ast', entry_fn: names.includes(operation) ? operation : names[0] } },
        python_source: source,
      };
    }
  }
  return null;
}

// The names that sim-ast-vm.py refuses (BANNED_NAMES there), for the provider prompt.
const REFUSED_NAMES = 'exec eval open compile getattr setattr delattr hasattr globals locals vars type object input print help dir breakpoint memoryview bytearray bytes super classmethod staticmethod property exit quit id hash iter next format repr chr ord isinstance issubclass callable set frozenset map filter lambda self cls os sys subprocess';

export function providerPrompt(blind) {
  const sections = [
    'You compile one prompt operation into a prompt-runtime.sim-ast.v1 artifact.',
    'Reply with exactly one JSON object and nothing else:',
    '{"schema_version":"prompt-runtime.sim-ast.v1","vm_version":"1","classification":"compilable",' +
      '"operations":{"<operation>":{"mode":"ast","entry_fn":"<function>"}},"python_source":"<python>"}',
    'If the prompt cannot be expressed in the subset, set "classification" to "interpreted-only".',
    'python_source is a small Python 3 subset. The sandbox refuses anything else:',
    '- Top level: only def functions with plain positional parameters (literal defaults allowed) and NAME = literal',
    '  constants. No nested def, decorators, annotations, *args, **kwargs or keyword-only parameters.',
    '- Statements: assignment (names, tuple unpacking, items), augmented assignment, if/elif/else, for, while,',
    '  break, continue, pass, return, del of items, expression calls. No for-else, while-else, import, class, lambda,',
    '  try, raise, assert, with, global, nonlocal, async, yield or match.',
    '- Expressions: + - * / // % ** and unary - + not; and or; comparisons; x if c else y; indexing and slicing;',
    '  list, tuple and dict literals; list and dict comprehensions and generator expressions; f-strings without',
    '  format specs or !r/!s. No set literals or set comprehensions, bitwise operators, walrus, * or ** unpacking.',
    '- is and is not only with None, True or False on one side (x is None, flag is True). Otherwise use == and !=.',
    '- Constants: None, True, False, finite numbers and strings. No bytes.',
    '- Names never start with __ and are never: ' + REFUSED_NAMES + '.',
    '  isinstance and type do not exist: rely on the input shape that the prompt describes.',
    '- Never reuse a builtin, capability or function name as a variable or parameter.',
    'Allowed builtins: len range min max sum abs int float str bool list dict sorted reversed enumerate zip any all round.',
    'Allowed methods: str lower upper strip lstrip rstrip split join startswith endswith replace find count index',
    'isdigit isalpha isalnum title capitalize; list append extend pop insert index count copy reverse sort;',
    'dict get keys values items copy pop setdefault update. Attributes are only these method calls.',
    'Call builtins, your functions and capabilities only by name (never store them in a variable). No keyword',
    'arguments, except sorted(x, reverse=True).',
    'Capabilities: world_get(field[, default]), world_set(field, value), world_delete(field),',
    'port(binding_id, args), call_prompt(path, operation, args), clock(), randomness(),',
    'fail(code[, reason[, details]]) for a domain error. The entry function takes one argument: the input object.',
    'Return JSON values only: None, bool, int, float, str, list, dict with string keys.',
    '',
    'Target: ' + JSON.stringify(blind.target),
    'Declared ports: ' + JSON.stringify(blind.declared_ports ?? []),
    '',
    '--- Prompt ---',
    blind.prompt,
  ];
  for (const source of blind.sources ?? []) sections.push('', '--- Source ' + source.path + ' ---', source.text);
  for (const item of blind.interfaces ?? []) sections.push('', '--- Called interface ' + item.path + ' ---', item.text);
  return sections.join('\n') + '\n';
}

// Kill the whole process group, also after the leader exited, so grandchildren never outlive a run.
function killGroup(child) {
  if (!child?.pid) return;
  try { process.kill(-child.pid, 'SIGKILL'); }
  catch {
    if (child.exitCode === null && child.signalCode === null) {
      try { child.kill('SIGKILL'); } catch { /* already gone */ }
    }
  }
}

export function createPddModuleHost(options = {}) {
  const local = { ...DEFAULTS, ...options.limits };
  const python = options.python === undefined ? findExecutable('python3') : findExecutable(options.python);
  const vmPath = options.vmPath ?? VM_PATH;
  const env = options.env ?? process.env;
  const generator = typeof options.generate === 'function'
    ? { kind: 'function', generate: options.generate }
    : {
      kind: options.provider ?? 'builtin',
      command: options.providerCommand,
      args: options.providerArgs,
      model: options.model === undefined || options.model === null || options.model === ''
        ? null
        : (() => {
          if (!isSafeRequestedSetting(options.model)) {
            throw new TypeError('Invalid Client JIT compiler model identifier');
          }
          return normalizeRequestedSetting(options.model);
        })(),
      effort: options.effort === undefined || options.effort === null || options.effort === ''
        ? null
        : (() => {
          if (!isSafeRequestedSetting(options.effort, { isEffort: true })) {
            throw new TypeError('Invalid Client JIT compiler effort identifier');
          }
          return normalizeRequestedSetting(options.effort, { isEffort: true });
        })(),
      strict: Boolean(options.strictCompiler),
    };
  if (!['function', 'builtin', 'auto'].includes(generator.kind) && !PROVIDERS.includes(generator.kind)) {
    throw new TypeError('Unknown Client JIT generator: ' + generator.kind);
  }
  const onEvent = typeof options.onEvent === 'function' ? options.onEvent : () => {};

  function runVm(mode, request, { capabilities = {}, timeMs, outputBytes = local.outputBytes, signal } = {}) {
    const validating = mode === '--validate';
    const failure = (status, code, reason) => validating ? { ok: false, code, reason } : fault(status, code, reason);
    if (!python) return Promise.resolve(failure('unavailable', 'python-unavailable', 'Python 3 is not on PATH.'));
    if (signal?.aborted) return Promise.resolve(failure('cancelled', 'execution-cancelled', 'The caller cancelled the execution.'));
    return new Promise(resolve => {
      let settled = false;
      let child;
      let timer;
      let queue = Promise.resolve();
      const finish = value => {
        if (settled) return;
        settled = true;
        clearTimeout(timer);
        signal?.removeEventListener('abort', onAbort);
        killGroup(child);
        resolve(value);
      };
      const onAbort = () => finish(failure('cancelled', 'execution-cancelled', 'The caller cancelled the execution.'));
      try {
        child = spawn(python, ['-I', '-S', vmPath, mode], {
          cwd: tmpdir(), env: { LANG: 'C.UTF-8', LC_ALL: 'C.UTF-8' }, stdio: ['pipe', 'pipe', 'pipe'], detached: true,
        });
      } catch {
        finish(failure('unavailable', 'python-unavailable', 'Python 3 could not start.'));
        return;
      }
      child.on('error', () => finish(failure('unavailable', 'python-unavailable', 'Python 3 could not start.')));
      child.stdin.on('error', () => {});
      child.stderr.resume();
      signal?.addEventListener('abort', onAbort, { once: true });
      timer = setTimeout(() => finish(failure('unknown', 'executor-timeout',
        'The local executor did not finish before its deadline.')), timeMs);
      let pending = Buffer.alloc(0);
      let total = 0;
      const budget = outputBytes + LINE_BYTES;
      child.stdout.on('data', chunk => {
        total += chunk.byteLength;
        if (total > budget) {
          finish(failure('unknown', 'output-limit', 'The local executor wrote more than its output limit.'));
          return;
        }
        pending = Buffer.concat([pending, chunk]);
        let newline;
        while ((newline = pending.indexOf(10)) >= 0) {
          const line = pending.subarray(0, newline).toString('utf8');
          pending = pending.subarray(newline + 1);
          queue = queue.then(() => handle(line)).catch(() =>
            finish(failure('unknown', 'executor-reply-malformed', 'The host could not serve the local executor.')));
        }
        if (pending.byteLength > LINE_BYTES) {
          finish(failure('unknown', 'output-limit', 'The local executor wrote more than its output limit.'));
        }
      });
      child.on('close', () => {
        queue.then(() => finish(failure('unknown', 'executor-exited', 'The local executor stopped without an outcome.')));
      });

      async function handle(line) {
        if (settled) return;
        let message;
        try { message = parseJson(line); }
        catch {
          finish(failure('unknown', 'executor-reply-malformed', 'The local executor wrote malformed output.'));
          return;
        }
        if (validating) {
          finish(plainObject(message) && typeof message.ok === 'boolean' ? message
            : failure('unknown', 'executor-reply-malformed', 'The local executor wrote malformed output.'));
          return;
        }
        if (plainObject(message) && Object.hasOwn(message, 'done')) {
          const done = message.done;
          if (!admittedFinal(done)) {
            finish(fault('unknown', 'executor-reply-malformed', 'The local executor wrote a malformed outcome.'));
          } else if (Buffer.byteLength(stringifyJson(done)) > outputBytes) {
            finish(fault('unknown', 'output-limit', 'The artifact result is larger than the output limit.'));
          } else {
            finish(done);
          }
          return;
        }
        if (!plainObject(message) || !Number.isSafeInteger(message.rpc) || !plainObject(message.params)) {
          finish(fault('unknown', 'executor-reply-malformed', 'The local executor wrote malformed output.'));
          return;
        }
        const reply = await serve(message, capabilities);
        if (!settled) child.stdin.write(stringifyJson(reply) + '\n');
      }
      child.stdin.write(stringifyJson(request) + '\n');
    });
  }

  async function serve({ rpc, method, params }, capabilities) {
    const effect = method === 'port' || method === 'call_prompt';
    const name = { world: 'world', clock: 'clock', randomness: 'randomness', port: 'invokeEffect', call_prompt: 'invokePrompt' }[method];
    if (!name || typeof capabilities[name] !== 'function') return { rpc, refused: true };
    try {
      if (method === 'port') return { rpc, outcome: closedOutcome(await capabilities.invokeEffect(params.name, params.args)) };
      if (method === 'call_prompt') {
        return { rpc, outcome: closedOutcome(await capabilities.invokePrompt(params.path, params.operation, params.args)) };
      }
      return { rpc, value: await capabilities[name]() };
    } catch {
      return effect ? { rpc, outcome: fault('unknown', 'capability-failed', 'A host capability failed.') }
        : { rpc, error: 'capability-failed' };
    }
  }

  function executionLimits(limits = {}) {
    const timeMs = positive(limits.timeMs, local.timeMs);
    return {
      timeMs,
      outputBytes: positive(limits.outputBytes, local.outputBytes),
      memoryBytes: positive(limits.memoryBytes, local.memoryBytes),
    };
  }

  async function runArtifact(artifact, operation, input, capabilities, limits, signal) {
    const bounds = executionLimits(limits);
    return runVm('--execute', {
      artifact, operation, input,
      limits: {
        steps: local.steps, output_bytes: bounds.outputBytes, memory_bytes: bounds.memoryBytes,
        cpu_seconds: Math.ceil(bounds.timeMs / 1000) + 1,
      },
    }, { capabilities, timeMs: bounds.timeMs, outputBytes: bounds.outputBytes, signal });
  }

  // Returns {output, observed_model, observed_effort} or {code, reason, observed_model, observed_effort};
  // never holds the prompt, vectors, credentials, session IDs, or local paths.
  async function runProvider(name, blind, signal) {
    const command = findExecutable(generator.command ?? name, env);
    if (!command) {
      return {
        code: 'provider-failed',
        reason: name + ' is not on PATH.',
        observed_model: COMPILER_UNKNOWN,
        observed_effort: COMPILER_UNKNOWN,
      };
    }
    const buildDefaultArgs = () => {
      if (name.endsWith('codex')) {
        const codexArgs = ['exec', '--skip-git-repo-check', '--sandbox', 'read-only'];
        if (generator.model) codexArgs.push('--model', generator.model);
        if (generator.effort) codexArgs.push('-c', 'model_reasoning_effort=' + JSON.stringify(generator.effort));
        codexArgs.push('-');
        return codexArgs;
      }
      const claudeArgs = ['-p'];
      if (generator.model) claudeArgs.push('--model', generator.model);
      if (generator.effort) claudeArgs.push('--effort', generator.effort);
      claudeArgs.push('--output-format', 'json');
      return claudeArgs;
    };
    const args = generator.args ?? buildDefaultArgs();
    // An empty folder keeps the provider blind to the repository, its Stories and its tests.
    const cwd = mkdtempSync(join(tmpdir(), 'pdd-jit-generate-'));
    try {
      return await new Promise((resolve, reject) => {
        let child;
        let size = 0;
        const chunks = [];
        let stderrHead = '';
        let stderrTail = '';
        const done = value => {
          clearTimeout(timer);
          signal?.removeEventListener('abort', onAbort);
          killGroup(child);
          resolve(value);
        };
        const onAbort = () => {
          clearTimeout(timer);
          killGroup(child);
          reject(signal.reason);
        };
        const timer = setTimeout(() => done({ code: 'provider-timeout',
          reason: name + ' did not answer within ' + Math.round(local.providerMs / 1000) + ' s.' }), local.providerMs);
        signal?.addEventListener('abort', onAbort, { once: true });
        child = spawn(command, args, { cwd, env: { ...env }, stdio: ['pipe', 'pipe', 'pipe'], detached: true });
        child.on('error', () => done({ code: 'provider-failed', reason: name + ' could not start.' }));
        child.stderr.on('data', chunk => {
          const text = chunk.toString('utf8');
          if (stderrHead.length < 4096) stderrHead = (stderrHead + text).slice(0, 4096);
          stderrTail = (stderrTail + text).slice(-4096);
        });
        child.stdin.on('error', () => {});
        child.stdout.on('data', chunk => {
          size += chunk.byteLength;
          if (size > local.providerBytes) {
            done({ code: 'provider-output-limit', reason: name + ' wrote more than ' + local.providerBytes + ' bytes.' });
          } else chunks.push(chunk);
        });
        child.on('close', code => {
          const rawStdout = Buffer.concat(chunks).toString('utf8');
          const meta = parseProviderMetadata(name, rawStdout, stderrHead);
          if (code === 0 && !meta.isError) {
            return done({
              output: meta.textOutput,
              observed_model: meta.observed_model,
              observed_effort: meta.observed_effort,
            });
          }
          const requestedAny = Boolean(generator.model || generator.effort);
          const tailLines = stderrTail.split(/\r?\n/).map(line => line.trim()).filter(Boolean);
          const lastRaw = tailLines.at(-1) ?? '';
          // Restrict unsupported-setting classification strictly to runs where --model or --effort was
          // actually requested, inspecting only structured provider error text or explicit CLI error lines
          // (never arbitrary reasoning/transcript lines in stderrHead).
          const errorDiagnosticCandidates = [
            meta.isError ? meta.errorText : '',
            ...tailLines.slice(-4).filter(line => /^(?:error|fatal|invalid|unsupported|unknown|model|effort|reasoning)\b/i.test(line)),
            lastRaw,
          ].filter(Boolean).join('\n');
          const isUnsupported = requestedAny && UNSUPPORTED_SETTING_RE.test(errorDiagnosticCandidates);
          // Positive allowlist only for non-unsupported diagnostics so arbitrary stderr/prompt prose never leaks.
          const safeLast = SAFE_DIAGNOSTIC_RE.test(lastRaw) ? lastRaw : '';
          const sanitizedReason = isUnsupported
            ? `${name} rejected the requested compiler model or reasoning effort as unsupported.`
            : `${name} exited with code ${code}${safeLast ? ': ' + safeLast : '.'}`;
          done({
            code: isUnsupported ? 'unsupported_compiler_setting' : 'provider-failed',
            reason: sanitizedReason,
            observed_model: meta.observed_model,
            observed_effort: meta.observed_effort,
          });
        });
        child.stdin.end(providerPrompt(blind));
      });
    } finally {
      rmSync(cwd, { recursive: true, force: true });
    }
  }

  async function validateBytes(bytes, vectors, { signal, target, profile } = {}) {
    const reject = (code, reason) => ({ approved: false, evidence: { code, ...(reason ? { reason } : {}) } });
    const artifact = decodeArtifact(bytes, local.artifactBytes);
    if (!artifact || !Object.hasOwn(artifact.operations, target?.operation)) return reject('artifact-invalid');
    if (!Array.isArray(vectors) || !vectors.length) return reject('vectors-missing');
    if (!Array.isArray(profile) || !profile.length) return reject('profile-missing');
    const verdict = await runVm('--validate', { artifact, operation: target.operation }, {
      timeMs: local.validateMs, signal,
    });
    if (verdict.ok !== true || !Array.isArray(verdict.uses)) {
      // The checker sentence names the refused construct; it holds no input or expected value.
      return reject(verdict.code ?? 'ast-rejected', typeof verdict.reason === 'string' ? verdict.reason.slice(0, 200) : undefined);
    }
    const granted = new Set(profile);
    const covered = {
      world_get: granted.has('world-read') || granted.has('world-write'),
      world_set: granted.has('world-write'), world_delete: granted.has('world-write'),
      port: RESOURCE_PROFILES.some(item => granted.has(item)), call_prompt: granted.has('nested-call'),
    };
    if (verdict.uses.some(use => covered[use] === false)) return reject('profile-not-covered');
    for (const [index, vector] of vectors.entries()) {
      signal?.throwIfAborted();
      if (!plainObject(vector)) return reject('vector-invalid');
      const outcome = await runArtifact(artifact, target.operation, vector.input, vectorCapabilities(vector),
        { timeMs: local.timeMs }, signal);
      if (!vectorMatches(vector, outcome)) {
        return { approved: false, evidence: { code: 'vector-mismatch', vector: index, vectors: vectors.length } };
      }
    }
    return {
      approved: true, profile: [...profile].sort(),
      evidence: { abi: SIM_AST_ABI, vm_version: VM_VERSION, vectors: vectors.length, uses: verdict.uses },
    };
  }

  const host = {
    async generate(inputs, { signal } = {}) {
      const blind = blindInputs(inputs);
      signal?.throwIfAborted();
      let used = generator.kind;
      const explicitSettings = Boolean(generator.model || generator.effort);
      // auto: an authored block needs no AI unless explicit --model/--effort requests an AI compiler.
      if (used === 'auto') used = (!explicitSettings && lowerFenced(blind)) ? 'builtin' : detectProvider(env);
      const ai = PROVIDERS.includes(used);
      const hasCompilerTracking = Boolean(generator.model || generator.effort || generator.strict || options.trackCompiler);
      const emitCompilerEvent = (baseEvent, compiler, extra = null) => {
        onEvent(hasCompilerTracking && compiler ? { ...baseEvent, ...(extra ?? {}), compiler } : baseEvent);
      };
      const fail = (code, reason, { observedModel = COMPILER_UNKNOWN, observedEffort = COMPILER_UNKNOWN, runKind = 'failed' } = {}) => {
        const compiler = evaluateCompilerReceipt({
          provider: used ?? 'auto',
          requested_model: generator.model ?? null,
          requested_effort: generator.effort ?? null,
          strict: generator.strict ?? false,
          run_kind: (code === 'unsupported_compiler_setting' || code === 'unsupported-compiler-setting') ? 'unsupported' : runKind,
          observed_model: observedModel,
          observed_effort: observedEffort,
        });
        emitCompilerEvent({ event: 'generate', generator: used ?? 'auto', ai, ok: false, code, reason }, compiler);
        return new Uint8Array(0);
      };
      if (!used) return fail('no-local-agent', NO_AGENT_MESSAGE);
      const check = validateCompilerSettings(used, { model: generator.model, effort: generator.effort });
      if (!check.ok) return fail(check.code, check.reason, { runKind: 'unsupported' });
      let output;
      let observedModel = used === 'builtin' ? 'builtin' : COMPILER_UNKNOWN;
      let observedEffort = COMPILER_UNKNOWN;
      if (used === 'function') output = await generator.generate(blind, { signal });
      else if (used === 'builtin') output = lowerFenced(blind);
      else {
        const run = await runProvider(used, blind, signal);
        signal?.throwIfAborted();
        observedModel = run.observed_model ?? COMPILER_UNKNOWN;
        observedEffort = run.observed_effort ?? COMPILER_UNKNOWN;
        if (run.code) {
          return fail(run.code, run.reason, { observedModel, observedEffort });
        }
        output = run.output;
      }
      signal?.throwIfAborted();
      if (output instanceof Uint8Array) output = decodeArtifact(output, local.artifactBytes);
      else if (typeof output === 'string') output = extractJson(output);
      const operation = blind.target.operation;
      if (used === 'builtin' && !output) return fail('no-sim-ast-block', 'The prompt has no sim-ast block for ' + operation + '.', { observedModel, observedEffort });
      if (plainObject(output) && output.classification === 'interpreted-only') {
        return fail('interpreted-only', 'The agent says ' + operation + ' cannot run as a local program (interpreted-only).', { observedModel, observedEffort });
      }
      const bytes = encodeArtifact(output, operation, local.artifactBytes);
      if (!bytes.byteLength) return fail('artifact-invalid', 'The generated reply is not a valid sim-ast artifact for ' + operation + '.', { observedModel, observedEffort });
      const compiler = evaluateCompilerReceipt({
        provider: used,
        requested_model: generator.model ?? null,
        requested_effort: generator.effort ?? null,
        strict: generator.strict ?? false,
        run_kind: 'generated',
        observed_model: observedModel,
        observed_effort: observedEffort,
      });
      if (!compiler.accepted) {
        const reason = compiler.error_code === 'compiler_mismatch'
          ? `Compiler mismatch: requested model=${compiler.requested_model ?? 'default'} effort=${compiler.requested_effort ?? 'default'}, observed model=${compiler.observed_model} effort=${compiler.observed_effort}.`
          : `Compiler settings could not be verified: observed model=${compiler.observed_model} effort=${compiler.observed_effort}.`;
        emitCompilerEvent(
          { event: 'generate', generator: used, ai, ok: false, code: compiler.error_code, reason },
          compiler,
        );
        return new Uint8Array(0);
      }
      const artifact_digest = createHash('sha256').update(bytes).digest('hex');
      emitCompilerEvent({ event: 'generate', generator: used, ai, ok: true }, compiler, { artifact_digest, target: blind.target });
      return bytes;
    },

    async validate(bytes, vectors, options = {}) {
      const verdict = await validateBytes(bytes, vectors, options);
      onEvent({ event: 'validate', approved: verdict.approved, ...(verdict.approved ? {} : verdict.evidence) });
      return verdict;
    },

    async execute({ bytes, target, input, capabilities = {}, limits = {}, signal } = {}) {
      const artifact = decodeArtifact(bytes, local.artifactBytes);
      if (!artifact) return fault('refused', 'artifact-invalid', 'The artifact bytes are not a valid sim-ast.v1 record.');
      if (!Object.hasOwn(artifact.operations, target?.operation)) {
        return fault('unavailable', 'operation-missing', 'The artifact does not implement this operation.');
      }
      const outcome = await runArtifact(artifact, target.operation, input, capabilities, limits, signal);
      onEvent({ event: 'execute', status: outcome.status, target: { path: target.path, operation: target.operation } });
      return outcome;
    },
  };
  if (typeof options.invokeEffect === 'function') host.invokeEffect = options.invokeEffect;
  if (typeof options.reconcileEffect === 'function') host.reconcileEffect = options.reconcileEffect;
  Object.defineProperty(host, 'generator', { value: generator.kind, enumerable: false });
  Object.defineProperty(host, 'python', { value: python, enumerable: false });
  return host;
}

function asOutcome(value, code) {
  if (value === undefined) return fault('unavailable', code, 'The approved vector does not define this call.');
  return plainObject(value) && STATUSES.has(value.status) ? value : { status: 'returned', result: value };
}

function vectorCapabilities(vector) {
  const fields = plainObject(vector.world) ? vector.world : {};
  const declared = Array.isArray(vector.world_fields) ? vector.world_fields : Object.keys(fields);
  return {
    world: () => ({
      transaction_id: 'validation', base_revision: '0', view_revision: '0', fields: structuredClone(fields),
      field_versions: Object.fromEntries(declared.map(field => [field, '0'])),
    }),
    invokeEffect: name => asOutcome(vector.effects?.[name], 'vector-effect-missing'),
    invokePrompt: (path, operation) => asOutcome(vector.dependencies?.[path + '#' + operation], 'vector-dependency-missing'),
    clock: () => vector.clock ?? '2000-01-01T00:00:00Z',
    randomness: () => vector.randomness ?? 0,
  };
}

function applyWrites(fields, writes) {
  const world = structuredClone(fields);
  for (const patch of writes) {
    if (patch.kind === 'delete') delete world[patch.field];
    else world[patch.field] = patch.value;
  }
  return world;
}

function vectorMatches(vector, outcome) {
  if (Object.hasOwn(vector, 'expected_error')) {
    const expected = typeof vector.expected_error === 'string' ? { code: vector.expected_error } : vector.expected_error;
    if (outcome.status !== 'domain-error' || !plainObject(expected) ||
        !Object.entries(expected).every(([key, value]) => isDeepStrictEqual(normalize(outcome.error[key]), normalize(value)))) {
      return false;
    }
  } else if (outcome.status !== 'returned' || !Object.hasOwn(vector, 'expected') ||
      !isDeepStrictEqual(normalize(outcome.result), normalize(vector.expected))) {
    return false;
  }
  const writes = outcome.world_delta?.writes ?? [];
  if (Object.hasOwn(vector, 'expected_world')) {
    return isDeepStrictEqual(normalize(applyWrites(plainObject(vector.world) ? vector.world : {}, writes)),
      normalize(vector.expected_world));
  }
  return writes.length === 0;
}
