// Prompt: prompts/cli/runtime-seam.prompt.md

import { AsyncLocalStorage } from 'node:async_hooks';
import { spawnSync } from 'node:child_process';
import { createHash, randomUUID } from 'node:crypto';
import fs, { realpathSync } from 'node:fs';
import { createRequire, syncBuiltinESMExports } from 'node:module';
import { homedir, tmpdir } from 'node:os';
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import {
  CHECK_STATES,
  DRAFT_SERVER_TEXT,
  LIMITS,
  OPEN_STATES,
  PROVIDER_TEXT,
  PreflightError,
  STALE_HINT,
  TEST_SCHEMA,
  acquireCaseWriteOwnership as rawAcquireCaseWriteOwnership,
  acquireRuntimeBatchLock,
  allowsRuntimePath,
  applyPendingCase as rawApplyPendingCase,
  applyPendingCaseWithHandoff as rawApplyPendingCaseWithHandoff,
  askAgent as runtimeAskAgent,
  baselineReport,
  buildAgentInput,
  buildCheckPlan as runtimeBuildCheckPlan,
  buildClauseTable,
  buildProjectCard as runtimeBuildProjectCard,
  captureSource as rawCaptureSource,
  causeText,
  checkInput,
  checkPlanResultLines,
  checkPlanResults,
  checkRuntimeHealth as runtimeCheckHealth,
  cleanText,
  compileLocalManifest,
  composeProductTry as runtimeComposeProductTry,
  coverageText,
  createAgentBridge as runtimeCreateAgentBridge,
  createLocalCommandBridge as runtimeCreateLocalCommandBridge,
  createSavedStoryEvidenceReader as rawCreateSavedStoryEvidenceReader,
  createStrictSourceAccess as rawCreateStrictSourceAccess,
  createTryGuide as runtimeCreateTryGuide,
  createTryTools as runtimeCreateTryTools,
  defaultLineReader,
  defaultMaxCalls,
  discoveryRefusal,
  discoveryVisibleFiles,
  estimateCheckCalls,
  evaluateCheckBudget,
  exactIntegerLeaves,
  exactNumberSpelling,
  exactValue,
  executableInterfaceText,
  executeLocalCommand,
  extractPromptClauses,
  fillHashes as rawFillHashes,
  findTests as rawFindTests,
  failedCheckCount,
  format,
  formatSize,
  formatWarningLines,
  gitFiles,
  hasProgress,
  hasPromptInterface,
  indexClauseTable,
  interfaceBlocks,
  interfaceFormatWarnings,
  interfaceKindProblems,
  interfaceSchemaProblems,
  isSecretPath,
  jsonRow,
  jsonSafe,
  loadRuntimeClient as runtimeLoadClient,
  loadRuntimeWorkspace,
  migrateRuntimeWorkspace as runtimeMigrateWorkspace,
  numberWarnings,
  observeTryCall as runtimeObserveTryCall,
  openCli as runtimeOpenCli,
  openServe as runtimeOpenServe,
  otherFiles,
  outcomeDone,
  outcomeFor,
  outcomeOverall,
  outcomeText,
  parsePromptFrontmatter,
  parseScenarioJson,
  planProgramCase,
  planProgramSession,
  preflight as rawPreflight,
  prepareProgramInvocation,
  providerText,
  productTapCallBound,
  progressText,
  progressTicker,
  projectAnswer,
  projectCheckReconciliation as rawProjectCheckReconciliation,
  promptMarkdownTargets,
  promptRefusal,
  promptSchemaRefusals,
  proseSha256,
  readAgentScenarios as rawReadAgentScenarios,
  readContractHistory as runtimeReadContractHistory,
  readPrompt,
  readTryOwner as runtimeReadTryOwner,
  reconcileCheckBatch as rawReconcileCheckBatch,
  reconcileCheckReceipt as rawReconcileCheckReceipt,
  reconcileStaleReservations as rawReconcileStaleReservations,
  refusalView as rawRefusalView,
  renderJson as rawRenderJson,
  renderText as rawRenderText,
  requireRuntimePath,
  resendableStoryChecks as rawResendableStoryChecks,
  resultOutcome,
  roundedNumberTokens,
  resultOverall,
  runCheck as runtimeRunCheck,
  runContracts as runtimeRunContracts,
  runDoorCall as runtimeRunDoorCall,
  runJobs as runtimeRunJobs,
  runMcp as runtimeRunMcp,
  runProgram as runtimeRunProgram,
  runShim as runtimeRunShim,
  runTry as runtimeRunTry,
  runtimeAgentPacketSlice,
  runtimeCheckPlanSlice,
  runtimeClientSlice as rawRuntimeClientSlice,
  runtimeOrigin,
  runtimeOutcomeSlice as rawRuntimeOutcomeSlice,
  runtimeOutputSlice as rawRuntimeOutputSlice,
  runtimePreflightSlice as rawRuntimePreflightSlice,
  runtimePromptClausesSlice,
  runtimeScenarioJsonSlice,
  runtimeWorkspaceMigrationStore as rawRuntimeWorkspaceMigrationStore,
  runtimeWorkspaceSlice,
  saveDoorCaseResult as rawSaveDoorCaseResult,
  saveLast as runtimeSaveLast,
  savedStoryEvidence as rawSavedStoryEvidence,
  scenarioShapeRefusal,
  schemaKeywordWarningLines,
  selectCheckTests,
  selectJourneys as rawSelectJourneys,
  sha256,
  sharedSourceFiles as rawSharedSourceFiles,
  sinceText,
  sourceFilePort,
  staleHint,
  stepTimeLimit,
  storyLines as rawStoryLines,
  stringifyScenarioJson,
  summaryLine as rawSummaryLine,
  tarFiles,
  tryUsage,
  tryUsageHeaders,
  tryUsageLine,
  validLink,
  validateLocalManifest,
  validateLocalRequest,
  validateStepClauses,
  version,
  withExactIntegers,
  workspace,
} from '@promptdriven/runtime-client';

const req = createRequire(import.meta.url);
const initialReadFileSync = fs.readFileSync;
const initialOpenSync = fs.openSync;
const initialCloseSync = fs.closeSync;
const initialLstatSync = fs.lstatSync;
const initialStatSync = fs.statSync;
const initialFstatSync = fs.fstatSync;
const TRY_LAUNCHER_URL = pathToFileURL(join(dirname(fileURLToPath(import.meta.url)), 'try-doors.mjs')).href;

export const NO_TESTS =
  'No tests found. The test of Story user_stories/S.md is S.json in a test or tests folder. Run `pdd help prompting` for the Story and scenario guide.';
export const STATE_EXIT_CODES = Object.freeze({
  passed: 0,
  failed: 1,
  unknown: 3,
  waiting: 3,
  sent: 3,
  partial: 3,
  queued: 3,
  running: 3,
  refused: 4,
  not_run: 5,
  'not run': 5,
});
export const COMMAND_EXIT_CODE = 2;
export const PROMPT_TESTS_LABEL = 'Prompt tests';
export const PROMPT_TESTS_WORDS = '(?:Prompt tests|Runtime check)';

let cachedVersion = null;
function clientVersion() {
  return (cachedVersion ??= JSON.parse(initialReadFileSync(new URL('../package.json', import.meta.url), 'utf8')).version);
}

let cachedRedaction = null;
function hostRedaction() {
  if (!cachedRedaction) {
    const { knownSecretValues, redactSecrets, rememberSecrets } = req('./secret-redaction.mjs');
    cachedRedaction = Object.freeze({ remember: rememberSecrets, redact: redactSecrets, known: knownSecretValues });
  }
  return cachedRedaction;
}

let cachedSelection = null;
function hostSelection() {
  return (cachedSelection ??= req('./test-selection.mjs'));
}

let cachedExit = null;
function hostExit() {
  return (cachedExit ??= req('./runtime-exit.mjs'));
}

let cachedScenarioCompiler = null;
function hostScenarioCompiler() {
  return (cachedScenarioCompiler ??= req('./scenario-compile.mjs'));
}

let cachedFileOwner = null;
function hostFileOwner() {
  return (cachedFileOwner ??= req('./file-owner.mjs'));
}

function lazyEvidenceEligibility({ root, producerRoot, tests, source_sha256, runId = null, stage = null } = {}, ports = {}) {
  const canonicalPath = ports.realpath ?? realpathSync;
  const runCapture = ports.captureSource ?? ((dir, options) => captureSource(dir, { ...options, allowMissingInterfaces: true }));
  const listGitFiles = ports.gitFiles ?? (dir => gitFiles(dir));
  let result = {
    state: 'unavailable',
    reason: 'source or ownership unavailable',
    runId: null,
    repo: null,
    producerRoot: null,
    tests: [],
    stage: null,
    sourceAnchor: null,
    source_sha256: source_sha256 ?? null,
  };
  try {
    const realRoot = canonicalPath(root);
    const realProducer = canonicalPath(producerRoot);
    if (
      !Array.isArray(tests)
      || !tests.length
      || tests.some(p => typeof p !== 'string' || !p || /[\\\x00-\x1f\x7f]/.test(p)
        || p.startsWith('/') || /^[A-Za-z]:/.test(p)
        || p.split('/').some(seg => !seg || seg === '.' || seg === '..' || seg.toLowerCase() === '.git'))
      || new Set(tests).size !== tests.length
    ) {
      return { ...result, state: 'unavailable', reason: 'Select nonempty unique safe authored-relative test paths.' };
    }
    const sortedTests = [...tests].sort();
    result = { ...result, producerRoot: realProducer, tests: sortedTests };
    if (!/^[a-f0-9]{64}$/.test(source_sha256 ?? '')) {
      return { ...result, state: 'ineligible', reason: 'original selected source identity is missing' };
    }
    if (runId !== null || (stage !== null && stage !== 'current')) {
      return { ...result, state: 'ineligible', reason: 'saved run/stage has no matching owned association' };
    }
    if (realRoot !== realProducer) {
      return { ...result, state: 'ineligible', reason: 'alternate producer has no owned workspace association' };
    }
    const visible = new Set(listGitFiles(realRoot));
    if (sortedTests.some(p => !visible.has(p))) {
      return { ...result, state: 'unavailable', reason: 'A selected authored source is missing or unavailable.' };
    }
    if (runCapture(realRoot, { tests: sortedTests, appMap: null }).sha256 !== source_sha256) {
      return { ...result, state: 'ineligible', reason: 'the exact selected source has changed' };
    }
    return {
      state: 'eligible',
      reason: null,
      runId: null,
      repo: null,
      producerRoot: realProducer,
      tests: sortedTests,
      stage: 'current',
      sourceAnchor: { root: realRoot, head: null },
      source_sha256,
    };
  } catch (error) {
    return { ...result, reason: String(error?.message ?? error).replace(/\s+/g, ' ').trim() };
  }
}

function lazyAllRuns() {
  return [];
}

let cachedProductDocuments = null;
function hostProductDocuments() {
  return (cachedProductDocuments ??= req('./product-documents.mjs'));
}

const scenarioOverlayStorage = new AsyncLocalStorage();
const scenarioOverlayOpenFds = new Map();
let scenarioFsHookInstalled = false;

function lookupScenarioOverlayVirtualText(store, rawPath) {
  if (!store || (typeof rawPath !== 'string' && !(rawPath instanceof URL))) return undefined;
  const strPath = rawPath instanceof URL ? fileURLToPath(rawPath) : rawPath;
  if (!strPath.endsWith('.json') || strPath.includes('/node_modules/') || strPath.endsWith('/package.json')) {
    return undefined;
  }
  if (store.map === undefined) {
    store.map = null;
    const root = store.root ?? repoTopRoot(store.cwd);
    store.map = (root ? buildScenarioOverlay(root, store.ports, { preserveRawLineCount: !store.interceptFd }) : null) ?? new Map();
  }
  if (!store.map || store.map.size === 0) return undefined;
  const direct = store.map.get(strPath) ?? store.map.get(resolve(strPath));
  if (direct !== undefined) return direct;
  try {
    return store.map.get(realpathSync(strPath));
  } catch {
    return undefined;
  }
}

function statWithVirtualSize(statObj, byteLength) {
  if (!statObj || typeof statObj.isFile !== 'function' || !statObj.isFile()) return statObj;
  const size = typeof statObj.size === 'bigint' ? BigInt(byteLength) : byteLength;
  return Object.assign(Object.create(Object.getPrototypeOf(statObj)), statObj, { size });
}

function ensureScenarioFsOverlay() {
  if (scenarioFsHookInstalled) return;
  scenarioFsHookInstalled = true;
  fs.openSync = function pddScenarioOpenSync(path, flags, mode) {
    const fd = initialOpenSync(path, flags, mode);
    const store = scenarioOverlayStorage.getStore();
    if (store?.interceptFd && typeof fd === 'number' && (typeof path === 'string' || path instanceof URL)) {
      const writeMask =
        (fs.constants?.O_WRONLY ?? 1) |
        (fs.constants?.O_RDWR ?? 2) |
        (fs.constants?.O_CREAT ?? 0) |
        (fs.constants?.O_TRUNC ?? 0);
      const numericFlags = typeof flags === 'number' ? flags : 0;
      if ((numericFlags & writeMask) === 0 && (typeof flags !== 'string' || flags.startsWith('r'))) {
        const strPath = path instanceof URL ? fileURLToPath(path) : path;
        if (strPath.endsWith('.json')) scenarioOverlayOpenFds.set(fd, resolve(strPath));
      }
    }
    return fd;
  };
  fs.closeSync = function pddScenarioCloseSync(fd) {
    scenarioOverlayOpenFds.delete(fd);
    return initialCloseSync(fd);
  };
  fs.lstatSync = function pddScenarioLstatSync(path, options) {
    const stat = initialLstatSync(path, options);
    const store = scenarioOverlayStorage.getStore();
    if (store?.interceptFd && stat && !stat.isSymbolicLink?.()) {
      const virtualText = lookupScenarioOverlayVirtualText(store, path);
      if (virtualText !== undefined) return statWithVirtualSize(stat, Buffer.byteLength(virtualText, 'utf8'));
    }
    return stat;
  };
  fs.statSync = function pddScenarioStatSync(path, options) {
    const stat = initialStatSync(path, options);
    const store = scenarioOverlayStorage.getStore();
    if (store?.interceptFd && stat) {
      const virtualText = lookupScenarioOverlayVirtualText(store, path);
      if (virtualText !== undefined) return statWithVirtualSize(stat, Buffer.byteLength(virtualText, 'utf8'));
    }
    return stat;
  };
  fs.fstatSync = function pddScenarioFstatSync(fd, options) {
    const stat = initialFstatSync(fd, options);
    const store = scenarioOverlayStorage.getStore();
    if (store?.interceptFd && stat) {
      const fdPath = scenarioOverlayOpenFds.get(fd);
      if (fdPath) {
        const virtualText = lookupScenarioOverlayVirtualText(store, fdPath);
        if (virtualText !== undefined) return statWithVirtualSize(stat, Buffer.byteLength(virtualText, 'utf8'));
      }
    }
    return stat;
  };
  fs.readFileSync = function pddScenarioReadFileSync(pathOrFd, options) {
    const store = scenarioOverlayStorage.getStore();
    if (store) {
      const targetPath =
        typeof pathOrFd === 'string' || pathOrFd instanceof URL
          ? pathOrFd
          : store.interceptFd && typeof pathOrFd === 'number'
            ? scenarioOverlayOpenFds.get(pathOrFd)
            : undefined;
      if (targetPath !== undefined) {
        const virtualText = lookupScenarioOverlayVirtualText(store, targetPath);
        if (virtualText !== undefined) {
          if (typeof options === 'string') return Buffer.from(virtualText, 'utf8').toString(options);
          if (options && typeof options === 'object' && options.encoding) {
            return Buffer.from(virtualText, 'utf8').toString(options.encoding);
          }
          return Buffer.from(virtualText, 'utf8');
        }
      }
    }
    return initialReadFileSync(pathOrFd, options);
  };
  syncBuiltinESMExports();
}

function withScenarioOverlay(lazyStore, fn) {
  if (!lazyStore) return fn();
  ensureScenarioFsOverlay();
  return scenarioOverlayStorage.run(lazyStore, fn);
}

function runWithScenarioOverlay(cwd, ports, fn) {
  const lazyOverlay = { cwd: cwd ?? process.cwd(), ports, map: undefined };
  return withScenarioOverlay(lazyOverlay, fn);
}

function repoTopRoot(cwd = process.cwd()) {
  if (typeof cwd !== 'string' || !cwd) return null;
  const res = spawnSync('git', ['rev-parse', '--show-toplevel'], {
    cwd,
    encoding: 'utf8',
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  return res.status === 0 && res.stdout.trim() ? res.stdout.trim() : null;
}

function gitHeadBlobOids(root, commit, paths) {
  if (!commit || !paths.length) return new Map();
  const res = spawnSync('git', ['ls-tree', '-z', commit, '--', ...paths], {
    cwd: root,
    maxBuffer: 64 * 1024 * 1024,
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  if (res.status !== 0) return new Map();
  const map = new Map();
  for (const rec of res.stdout.toString('utf8').split('\0')) {
    if (!rec) continue;
    const tab = rec.indexOf('\t');
    if (tab < 0) continue;
    const [mode, type, oid] = rec.slice(0, tab).trim().split(/\s+/);
    const p = rec.slice(tab + 1);
    if (p && oid && type === 'blob' && mode !== '120000') map.set(p, oid.toLowerCase());
  }
  return map;
}

function gitBlobHash(buf, commit) {
  const algo = typeof commit === 'string' && commit.length === 64 ? 'sha256' : 'sha1';
  return createHash(algo).update(`blob ${buf.length}\0`).update(buf).digest('hex');
}

function seamRedaction(ports = {}) {
  if (ports.redaction !== undefined && ports.redaction !== null) return ports.redaction;
  const host = hostRedaction();
  if (
    (ports.rememberSecrets === undefined || ports.rememberSecrets === null) &&
    (ports.redactSecrets === undefined || ports.redactSecrets === null)
  ) {
    return host;
  }
  return Object.freeze({
    remember: ports.rememberSecrets ?? host.remember,
    redact: ports.redactSecrets ?? host.redact,
    known: host.known,
  });
}

const LIVE_LOCAL_INCOMPATIBLE_CHECK_FLAGS = [
  '--lint', '--codex', '--local', '--remote', '--target',
  '--read', '--retry', '--retry-unresolved', '--reconcile', '--reconcile-stale', '--files', '--explain-bindings', '--app-map',
  '--screen', '--drawing', '--look', '--emit-v1', '--write', '--bind-criteria',
  '--affected', '--journeys', '--lf', '--cache-clear', '--diff', '--base', '--issue', '--request',
];
const LIVE_LOCAL_INCOMPATIBLE_TRY_FLAGS = [
  '--product', '--parts', '--journey', '--stop', '--save-last', '--no-wait', '--agent',
  '--cli', '--shell', '--serve', '--allow-origins', '--trust-proxy', '--serve-token', '--serve-header', '--data', '--show-data', '--quiet', '-q',
];
const isStandaloneProgramTarget = word =>
  typeof word === 'string' && (/\.prompt\.md$/i.test(word) || basename(word).toLowerCase() === 'app-map.json');

function validateLiveLocalOptions(rawOptions = {}, kind = 'check', cwd = process.cwd(), stderr = process.stderr) {
  const enabled = rawOptions['--live-local'];
  if (enabled === undefined || enabled === false) {
    if (rawOptions['--command-manifest'] !== undefined || rawOptions['--allow-live-writes'] !== undefined) {
      stderr.write('--command-manifest and --allow-live-writes require --live-local.\n');
      return { errorCode: 2 };
    }
    return { options: rawOptions };
  }
  if (
    enabled !== true ||
    typeof rawOptions['--command-manifest'] !== 'string' ||
    !rawOptions['--command-manifest'].trim() ||
    (rawOptions['--allow-live-writes'] !== undefined && typeof rawOptions['--allow-live-writes'] !== 'boolean')
  ) {
    stderr.write('--live-local requires an explicit --command-manifest path and Boolean write flag.\n');
    return { errorCode: 2 };
  }
  const incompatible = kind === 'try' ? LIVE_LOCAL_INCOMPATIBLE_TRY_FLAGS : LIVE_LOCAL_INCOMPATIBLE_CHECK_FLAGS;
  if (incompatible.some(flag => rawOptions[flag] !== undefined)) {
    stderr.write(
      kind === 'try'
        ? 'This option combination is unavailable with --live-local. Live Prompt Interpreter sessions must stay in the foreground.\n'
        : 'This option combination is unavailable with --live-local. Run pdd test --help.\n',
    );
    return { errorCode: 2 };
  }
  let manifestPath = rawOptions['--command-manifest'];
  if (!isAbsolute(manifestPath) && typeof cwd === 'string' && cwd) {
    const top = repoTopRoot(cwd);
    if (top && resolve(cwd) !== resolve(top)) {
      manifestPath = resolve(cwd, manifestPath);
    }
  }
  if (manifestPath === rawOptions['--command-manifest']) {
    return { options: rawOptions };
  }
  return { options: { ...rawOptions, '--command-manifest': manifestPath } };
}

async function withLiveLocalPorts(input, ports) {
  if (input?.options?.['--live-local'] !== true) return ports;
  const [{ createLiveLocalHost }] = await Promise.all([
    import('./core/live-local-host.mjs'),
    import('./secret-redaction.mjs'),
  ]);
  const defaults = createLiveLocalHost({
    env: ports.env ?? process.env,
    redaction: seamRedaction(ports),
    root: input?.cwd ?? input?.root ?? process.cwd(),
  });
  const liveLocal = withPortDefaults(ports.liveLocal ?? {}, defaults);
  liveLocal.journal = withPortDefaults(ports.liveLocal?.journal ?? {}, defaults.journal);
  return { ...ports, liveLocal };
}

function withPortDefaults(ports = {}, defaults = {}) {
  const merged = { ...ports };
  for (const [key, fallback] of Object.entries(defaults)) {
    if (merged[key] === undefined || merged[key] === null) {
      merged[key] = fallback;
    }
  }
  return merged;
}

function loadPreflightWorkspacePolicy(input) {
  try {
    return loadRuntimeWorkspace(input);
  } catch (error) {
    if (error?.code?.startsWith('workspace-')) {
      throw Object.assign(new PreflightError(4, error.message), { code: error.code });
    }
    throw error;
  }
}

function seamSelectionPorts(ports = {}) {
  const sel = hostSelection();
  return withPortDefaults(ports, {
    isStoryPath: sel.isStoryPath,
    hasAcceptance: sel.hasAcceptance,
    expectedTestPath: sel.expectedTestPath,
    matchTests: sel.matchTests,
    orphanSummary: sel.orphanSummary,
    selectTests: sel.selectTests,
    whyNoTests: sel.whyNoTests,
    NO_TESTS: sel.NO_TESTS,
    noTestsMessage: sel.NO_TESTS,
    findTests,
    captureSource,
  });
}

const IMPOSSIBLE_RVP_HINT = 'Port result_schema excluded simulation result_value_pointer (for example, synthesized {"type":"array"} instead of {"type":"object","properties":{"value":...}}). Set result_value_pointer to "" when the port returns the value directly, or state the exact returned JSON object keys in the prompt\'s Ports section so result_schema includes that pointer.';

function refusalView(item, secrets) {
  const view = rawRefusalView(item, secrets);
  if (view && view.code === 'impossible-result-value-pointer' && !String(view.hint ?? '').includes('result_value_pointer')) {
    return { ...view, hint: [view.hint, IMPOSSIBLE_RVP_HINT].filter(Boolean).join(' ') };
  }
  return view;
}

const TRY_STDOUT_LEGACY_RE = /^(?:It (?:ends in 24 hours, or with|keeps its original 24-hour expiry; stop it with): pdd\s+simulate\s+--stop |The Try page asks to approve |Stopped waiting\. The Try link stays open\. Run pdd\s+simulate\s+again)/m;

function normalizeLegacySimulateText(text) {
  let out = text;
  if (/\bpdd\s+simulate\b/i.test(out)) {
    out = out
      .replace(/\bpdd\s+simulate\s+--help\b/g, 'pdd . --help')
      .replace(/\bRun pdd\s+simulate\s+again\b/g, 'Run the command again')
      .replace(/\bReconnect with pdd\s+simulate\b/g, 'Reconnect with pdd <PROMPT.md|STORY>')
      .replace(/\bconnected pdd\s+simulate\b/g, 'connected Prompt Interpreter session')
      .replace(/\bpdd\s+simulate\s+takes one STORY\b/g, 'pdd takes one STORY or prompt file')
      .replace(/\bpdd\s+simulate\s+needs one story\b/gi, 'pdd needs one Story or prompt file')
      .replace(/\bpdd test and pdd\s+simulate\s+work\b/g, 'pdd test and direct pdd runs work')
      .replace(/\bpdd\s+simulate\s+(--[a-z][a-z0-9-]*)/g, 'pdd $1')
      .replace(/\bpdd\s+simulate\s+(?!(?:again|was|is|takes|work|works|cannot|needs|with)\b)([A-Za-z0-9_./'"-]+)/g, 'pdd $1');
  }
  if (/\b(?:PDD|Product|ordinary|whole-product|standalone)\s+Simulator\b/i.test(out)) {
    out = out
      .replace(/\bPDD Simulator\b/g, 'PDD Prompt Interpreter')
      .replace(/\bProduct Simulator\b/g, 'Product Prompt Interpreter')
      .replace(/\bordinary simulator\b/g, 'ordinary Prompt Interpreter')
      .replace(/\bwhole-product Simulator\b/g, 'whole-product Prompt Interpreter')
      .replace(/\bstandalone Simulator\b/g, 'standalone Prompt Interpreter');
  }
  return out;
}

function normalizeRuntimeHints(text, { stream = 'stderr' } = {}) {
  if (typeof text !== 'string') return text;
  let out = text.includes('--fill-hash')
    ? text.replace(/pdd\s+test\s+--fill-hash\b/g, 'pdd test').replace(/(?<!\s)\s+--fill-hash\b/g, '')
    : text;
  if (stream !== 'stdout') {
    out = normalizeLegacySimulateText(out);
  } else if (TRY_STDOUT_LEGACY_RE.test(out)) {
    out = normalizeLegacySimulateText(out);
  }
  if (out.includes('impossible-result-value-pointer') && !out.includes('result_value_pointer to ""')) {
    out = out.replace(/impossible-result-value-pointer(?![^\n]*result_value_pointer to "")/g, `impossible-result-value-pointer (${IMPOSSIBLE_RVP_HINT})`);
  }
  return out;
}

function normalizeHintStream(stream, streamName = 'stderr') {
  if (!stream || typeof stream.write !== 'function' || stream.__pddHintNormalized) return stream;
  return Object.assign(Object.create(stream), {
    __pddHintNormalized: true,
    ...(stream.isTTY !== undefined ? { isTTY: stream.isTTY } : {}),
    write(chunk, ...rest) {
      const text =
        typeof chunk === 'string'
          ? chunk
          : Buffer.isBuffer(chunk) || chunk instanceof Uint8Array
            ? Buffer.from(chunk).toString('utf8')
            : String(chunk);
      return stream.write(normalizeRuntimeHints(text, { stream: streamName }), ...rest);
    },
  });
}

function buildLegacyCriterionBindingLookup(root, ports = {}) {
  let cachedMap = null;
  const loadMap = () => {
    if (cachedMap !== null) return cachedMap;
    cachedMap = new Map();
    if (!root) return cachedMap;
    let realRoot;
    try {
      realRoot = realpathSync(root);
    } catch {
      return cachedMap;
    }
    const sel = hostSelection();
    const compiler = hostScenarioCompiler();
    const names = visibleStoryAndTestPaths(realRoot, { excludeFixtureProjects: false });
    const storyPaths = names.filter(p => sel.isStoryPath(p));
    const basenameCounts = new Map();
    for (const sp of storyPaths) {
      const stem = basename(sp, '.md');
      basenameCounts.set(stem, (basenameCounts.get(stem) ?? 0) + 1);
    }
    const matched = sel.matchTests(storyPaths, names).tests.filter(t => !t.problem);
    for (const entry of matched) {
      for (const testPath of entry.files ?? [entry.path]) {
        let rawText;
        try {
          const full = realpathSync(join(realRoot, testPath));
          if (full !== realRoot && !full.startsWith(realRoot + sep)) continue;
          rawText = initialReadFileSync(full, 'utf8');
        } catch {
          continue;
        }
        let parsed;
        try {
          parsed = compiler.parseExactScenarioJson(rawText);
        } catch {
          continue;
        }
        const effectiveStoryPath = typeof parsed?.story_path === 'string' && parsed.story_path
          ? parsed.story_path
          : entry.storyPath;
        if (!effectiveStoryPath) continue;
        let storySource;
        try {
          const fullStory = realpathSync(join(realRoot, effectiveStoryPath));
          if (fullStory !== realRoot && !fullStory.startsWith(realRoot + sep)) continue;
          storySource = initialReadFileSync(fullStory, 'utf8');
        } catch {
          continue;
        }
        const classification = compiler.classifyExplicitCriteriaBinding(parsed, {
          storyPath: effectiveStoryPath,
          storySource,
        });
        if (classification.kind !== 'legacy-unbound') continue;
        const stem = basename(effectiveStoryPath, '.md');
        const storyArg = (basenameCounts.get(stem) ?? 0) === 1 ? stem : effectiveStoryPath;
        const legacyLabel =
          classification.legacyIds.length === 1
            ? `legacy criterion ID ${JSON.stringify(classification.legacyIds[0])}`
            : `legacy criterion IDs ${classification.legacyIds.map(id => JSON.stringify(id)).join(', ')}`;
        const reason = `The test's criterion text already matches ${effectiveStoryPath}'s Acceptance criteria word for word, but ${legacyLabel} has no current ac-sha256-... content binding.`;
        const fix = `Bind matching criteria and checks on disk for review with: pdd lint --bind-criteria ${storyArg}`;
        cachedMap.set(testPath, {
          testPath,
          storyPath: effectiveStoryPath,
          reason,
          fix,
          message: `${reason} ${fix}`,
        });
      }
    }
    return cachedMap;
  };
  return testPathHint => {
    const map = loadMap();
    if (typeof testPathHint === 'string' && testPathHint) return map.get(testPathHint) ?? null;
    if (map.size === 1) return [...map.values()][0];
    return null;
  };
}

function rewriteMismatchList(items, lookup, fallbackPath = null) {
  if (!Array.isArray(items) || !items.length) return { items, changed: false };
  let changed = false;
  const emittedForPath = new Set();
  const next = [];
  for (const item of items) {
    if (!item || typeof item !== 'object' || item.code !== 'story-criterion-mismatch') {
      next.push(item);
      continue;
    }
    const candidatePath = item.file ?? item.path ?? fallbackPath;
    const info = lookup(candidatePath);
    if (!info) {
      next.push(item);
      continue;
    }
    changed = true;
    if (emittedForPath.has(info.testPath)) continue;
    emittedForPath.add(info.testPath);
    next.push({
      ...item,
      code: 'story-criterion-mismatch',
      ...(Object.hasOwn(item, 'file') ? { file: info.testPath } : { path: info.testPath }),
      ...(Object.hasOwn(item, 'at') ? { at: 'criteria' } : {}),
      section: 'criteria',
      reason: info.reason,
      fix: info.fix,
      hint: info.fix,
      message: info.message,
    });
  }
  return { items: changed ? next : items, changed };
}

function rewriteLegacyCriterionMismatchPayload(payload, lookup) {
  const result = payload?.result;
  if (!result || typeof result !== 'object') return false;
  let mutated = false;
  let singleResultTestPath = null;
  const listedTests = Array.isArray(result.tests)
    ? result.tests
    : Array.isArray(result.report?.lint?.tests)
      ? result.report.lint.tests
      : null;
  if (Array.isArray(listedTests) && listedTests.length === 1 && typeof listedTests[0]?.path === 'string') {
    singleResultTestPath = listedTests[0].path;
  }

  if (Array.isArray(result.problems)) {
    const r = rewriteMismatchList(result.problems, lookup, singleResultTestPath);
    if (r.changed) {
      result.problems = r.items;
      mutated = true;
    }
  }
  if (Array.isArray(result.refusals)) {
    const r = rewriteMismatchList(result.refusals, lookup, singleResultTestPath);
    if (r.changed) {
      result.refusals = r.items;
      mutated = true;
    }
  }
  if (result.report && typeof result.report === 'object') {
    if (Array.isArray(result.report.problems)) {
      const r = rewriteMismatchList(result.report.problems, lookup, singleResultTestPath);
      if (r.changed) {
        result.report.problems = r.items;
        mutated = true;
      }
    }
    if (result.report.refusal && typeof result.report.refusal === 'object') {
      const r = rewriteMismatchList([result.report.refusal], lookup, singleResultTestPath);
      if (r.changed && r.items[0]) {
        result.report.refusal = r.items[0];
        mutated = true;
      }
    }
    if (Array.isArray(result.report.lint?.tests)) {
      for (const t of result.report.lint.tests) {
        if (t && typeof t === 'object' && Array.isArray(t.refusals)) {
          const r = rewriteMismatchList(t.refusals, lookup, t.path ?? singleResultTestPath);
          if (r.changed) {
            t.refusals = r.items;
            if (typeof t.reason === 'string' && t.reason.includes('criteria')) t.reason = r.items[0]?.message ?? t.reason;
            mutated = true;
          }
        }
      }
    }
  }
  if (Array.isArray(result.tests)) {
    for (const t of result.tests) {
      if (t && typeof t === 'object' && Array.isArray(t.refusals)) {
        const r = rewriteMismatchList(t.refusals, lookup, t.path ?? singleResultTestPath);
        if (r.changed) {
          t.refusals = r.items;
          if (typeof t.reason === 'string' && t.reason.includes('criteria')) t.reason = r.items[0]?.message ?? t.reason;
          mutated = true;
        }
      }
    }
  }
  return mutated;
}

const AFFECTED_DISCLAIMER = 'Affected checks only; this is not a full workflow pass. Required full-pass gates still apply.';
const SANDBOX_FS_ERROR_CODES = new Set(['EACCES', 'EPERM', 'EROFS', 'ENOENT', 'ENOTDIR']);
const REFUSAL_HTTP_STATUSES = new Set([400, 413, 415, 422]);
const DIRECT_CLI_ALLOWED_OPTION_KEYS = new Set(['--data', '--fresh', '--show-data', '-q', '--quiet']);
const UUID_VALUE_RE = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;

class SeamAuthStop extends Error {
  constructor(exitCode, message) {
    super(message);
    this.name = 'SeamAuthStop';
    this.exitCode = exitCode;
  }
}

function resolveGhExecutable(env, preferred) {
  const pathEnv = env?.PATH ?? process.env.PATH ?? '';
  const pathSep = process.platform === 'win32' ? ';' : ':';
  const candidates = [
    ...(preferred ? [preferred] : []),
    ...pathEnv.split(pathSep).filter(Boolean).map(folder => join(folder, 'gh')),
  ];
  for (const candidate of candidates) {
    try {
      const stat = initialLstatSync(candidate);
      if (!stat.isFile() && !stat.isSymbolicLink()) continue;
      if (initialReadFileSync(candidate).subarray(0, 64).toString().includes('PDD Try launcher v1')) continue;
      return realpathSync(candidate);
    } catch { /* try next PATH entry */ }
  }
  return null;
}

function repoHasPlainMarkdownPrompt(cwd) {
  const root = repoTopRoot(cwd);
  if (!root) return false;
  let visible;
  try {
    visible = gitFiles(root);
  } catch {
    return false;
  }
  for (const rel of visible) {
    if (typeof rel !== 'string' || !rel.endsWith('.prompt.md')) continue;
    try {
      const text = initialReadFileSync(join(root, rel), 'utf8');
      if (interfaceBlocks(text).length === 0) return true;
    } catch { /* ignore unreadable file */ }
  }
  return false;
}

function wrapGhForLazyAuthStop(ports, { cwd, env, doorMode = false } = {}) {
  const effectiveEnv = env ?? ports?.env ?? process.env;
  const baseGh = typeof ports?.gh === 'function'
    ? ports.gh
    : (args => {
        const executable = resolveGhExecutable(effectiveEnv, ports?.ghPath);
        return executable
          ? spawnSync(executable, args, { encoding: 'utf8', env: effectiveEnv, stdio: ['ignore', 'pipe', 'pipe'], timeout: 60_000 })
          : { status: null, error: { code: 'ENOENT' } };
      });
  let plainCache = null;
  return args => {
    const result = baseGh(args);
    if (Array.isArray(args) && args[0] === 'auth' && args[1] === 'token') {
      const missingCli = result?.error?.code === 'ENOENT';
      const signedOut = !missingCli && (result?.status !== 0 || !String(result?.stdout ?? '').trim());
      if (missingCli || signedOut) {
        if (plainCache === null) plainCache = repoHasPlainMarkdownPrompt(cwd);
        if (plainCache) {
          throw new SeamAuthStop(
            doorMode ? 125 : 5,
            missingCli ? 'Install the GitHub CLI, then run gh auth login' : 'Run gh auth login',
          );
        }
      }
    }
    return result;
  };
}

function nearestExistingDir(targetPath) {
  let current = resolve(targetPath);
  for (let depth = 0; depth < 64; depth += 1) {
    try {
      initialLstatSync(current);
      return current;
    } catch (err) {
      if (err?.code !== 'ENOENT' && err?.code !== 'ENOTDIR') return current;
      const parent = dirname(current);
      if (parent === current) return current;
      current = parent;
    }
  }
  return current;
}

function probeRuntimeStateDirWritable(dirPath, { create = false } = {}) {
  try {
    const stat = initialStatSync(dirPath);
    if (!stat.isDirectory()) {
      return { ok: false, error: Object.assign(new Error('not a directory'), { code: 'ENOTDIR' }) };
    }
    fs.accessSync(dirPath, fs.constants.R_OK | fs.constants.W_OK | fs.constants.X_OK);
    return { ok: true, error: null };
  } catch (err) {
    if (err?.code !== 'ENOENT') return { ok: false, error: err };
  }
  if (!create) {
    const ancestor = nearestExistingDir(dirPath);
    try {
      const st = initialStatSync(ancestor);
      if (!st.isDirectory()) {
        return { ok: false, error: Object.assign(new Error('not a directory'), { code: 'ENOTDIR' }) };
      }
      fs.accessSync(ancestor, fs.constants.W_OK | fs.constants.X_OK);
      return { ok: true, error: null };
    } catch (err) {
      return { ok: false, error: err };
    }
  }
  try {
    fs.mkdirSync(dirPath, { recursive: true, mode: 0o700 });
    fs.accessSync(dirPath, fs.constants.R_OK | fs.constants.W_OK | fs.constants.X_OK);
    return { ok: true, error: null };
  } catch (err) {
    return { ok: false, error: err };
  }
}

function isSafeOwnedFallbackDir(dirPath, realRoot) {
  try {
    if (realRoot && isPathInside(realishPath(dirPath), realRoot)) return false;
    const st = initialLstatSync(dirPath);
    if (st.isSymbolicLink() || !st.isDirectory()) return false;
    if (typeof process.getuid === 'function' && st.uid !== process.getuid()) return false;
    fs.accessSync(dirPath, fs.constants.R_OK | fs.constants.W_OK | fs.constants.X_OK);
    return true;
  } catch {
    return false;
  }
}

function allocateSandboxFallbackStateDir(baseEnv, realRoot, { create = true } = {}) {
  const tmpBase = resolve(
    typeof baseEnv?.TMPDIR === 'string' && baseEnv.TMPDIR.trim() ? baseEnv.TMPDIR.trim() : tmpdir(),
  );
  if (realRoot && isPathInside(realishPath(tmpBase), realRoot)) return null;
  const uidTag = typeof process.getuid === 'function' ? String(process.getuid()) : 'user';
  const deterministic = join(tmpBase, `pdd-runtime-${uidTag}`);

  if (!create) {
    return isSafeOwnedFallbackDir(deterministic, realRoot) ? deterministic : null;
  }

  let deterministicExists = false;
  try {
    initialLstatSync(deterministic);
    deterministicExists = true;
  } catch (err) {
    if (err?.code !== 'ENOENT') return null;
  }

  if (!deterministicExists) {
    try {
      fs.mkdirSync(deterministic, { mode: 0o700 });
      fs.chmodSync(deterministic, 0o700);
      if (isSafeOwnedFallbackDir(deterministic, realRoot)) return deterministic;
    } catch { /* fall through to private mkdtemp */ }
  } else if (isSafeOwnedFallbackDir(deterministic, realRoot)) {
    try { fs.chmodSync(deterministic, 0o700); } catch { /* keep writable owned dir */ }
    return deterministic;
  }

  try {
    const privateDir = fs.mkdtempSync(join(tmpBase, 'pdd-runtime-'));
    fs.chmodSync(privateDir, 0o700);
    return isSafeOwnedFallbackDir(privateDir, realRoot) ? privateDir : null;
  } catch {
    return null;
  }
}

function prepareRuntimeStateEnv({
  env = process.env,
  cwd = process.cwd(),
  needsWrite = true,
  forceFallback = false,
  stderr = null,
  quiet = false,
} = {}) {
  const baseEnv = env ?? process.env;
  const root = repoTopRoot(cwd);
  const realRoot = root ? realishPath(root) : null;
  const explicitRaw = typeof baseEnv?.PDD_STATE_DIR === 'string' ? baseEnv.PDD_STATE_DIR.trim() : '';

  if (explicitRaw) {
    const explicitDir = resolve(explicitRaw);
    if (realRoot && isPathInside(realishPath(explicitDir), realRoot)) {
      return { env: baseEnv, stateDir: explicitDir, defaultDir: explicitDir, explicit: true, fellBack: false, error: null };
    }
    if (!needsWrite) {
      return { env: baseEnv, stateDir: explicitDir, defaultDir: explicitDir, explicit: true, fellBack: false, error: null };
    }
    const check = probeRuntimeStateDirWritable(explicitDir, { create: false });
    if (check.ok && !forceFallback) {
      return { env: baseEnv, stateDir: explicitDir, defaultDir: explicitDir, explicit: true, fellBack: false, error: null };
    }
    if (check.error && SANDBOX_FS_ERROR_CODES.has(check.error.code)) {
      return {
        env: baseEnv,
        stateDir: null,
        defaultDir: explicitDir,
        explicit: true,
        fellBack: false,
        error: {
          exitCode: 2,
          message: `Cannot write PDD_STATE_DIR "${explicitDir}" (${check.error.code}). Point PDD_STATE_DIR to a writable folder outside this repository and rerun.`,
        },
      };
    }
    return { env: baseEnv, stateDir: explicitDir, defaultDir: explicitDir, explicit: true, fellBack: false, error: null };
  }

  const home = typeof baseEnv?.HOME === 'string' && baseEnv.HOME.trim() ? baseEnv.HOME.trim() : homedir();
  const defaultDir = resolve(join(home, '.pdd', 'runtime'));
  if (realRoot && isPathInside(realishPath(defaultDir), realRoot)) {
    return { env: baseEnv, stateDir: defaultDir, defaultDir, explicit: false, fellBack: false, error: null };
  }

  const probe = forceFallback
    ? { ok: false, error: Object.assign(new Error('not writable'), { code: 'EACCES' }) }
    : probeRuntimeStateDirWritable(defaultDir, { create: false });
  if (probe.ok) {
    return { env: baseEnv, stateDir: defaultDir, defaultDir, explicit: false, fellBack: false, error: null };
  }
  if (!probe.error || !SANDBOX_FS_ERROR_CODES.has(probe.error.code)) {
    return { env: baseEnv, stateDir: defaultDir, defaultDir, explicit: false, fellBack: false, error: null };
  }

  const fallbackDir = allocateSandboxFallbackStateDir(baseEnv, realRoot, { create: needsWrite });
  if (fallbackDir) {
    if (needsWrite && !quiet && stderr && typeof stderr.write === 'function') {
      stderr.write(`Note: ${defaultDir} is not writable (${probe.error.code}); using ${fallbackDir} for PDD runtime state (override with PDD_STATE_DIR).\n`);
    }
    return {
      env: { ...baseEnv, PDD_STATE_DIR: fallbackDir },
      stateDir: fallbackDir,
      defaultDir,
      explicit: false,
      fellBack: true,
      error: null,
    };
  }

  if (!needsWrite) {
    return { env: baseEnv, stateDir: defaultDir, defaultDir, explicit: false, fellBack: false, error: null };
  }
  return {
    env: baseEnv,
    stateDir: null,
    defaultDir,
    explicit: false,
    fellBack: false,
    error: {
      exitCode: 2,
      message: `Cannot write PDD runtime state directory "${defaultDir}" (${probe.error.code}), and temporary fallback is unavailable. Set PDD_STATE_DIR to a writable folder outside this repository and rerun.`,
    },
  };
}

function isRuntimeStateMkdirError(error, stateDir) {
  if (!error || !SANDBOX_FS_ERROR_CODES.has(error.code)) return false;
  if (error.syscall === 'mkdir') return true;
  const msg = String(error.message ?? '');
  return msg.includes('mkdir') && (!stateDir || msg.includes(stateDir) || msg.includes('.pdd/runtime'));
}

function extractValidationFieldSummary(errorObj, details) {
  const fields = [];
  const push = value => {
    if (typeof value !== 'string') return;
    const trimmed = value.trim();
    if (trimmed && !fields.includes(trimmed)) fields.push(trimmed);
  };
  const pushItem = item => {
    if (typeof item === 'string') { push(item); return; }
    if (!isPlainObject(item)) return;
    push(item.field);
    push(item.path);
    push(item.name);
    push(item.parameter);
    push(item.param);
    if (Array.isArray(item.loc) && item.loc.length > 0) {
      push(item.loc.map(part => String(part ?? '')).filter(Boolean).join('.'));
    } else {
      push(item.loc);
    }
  };

  push(errorObj?.field);
  if (isPlainObject(details)) {
    push(details.field);
    push(details.path);
    push(details.parameter);
    push(details.param);
    if (Array.isArray(details.fields)) {
      for (const item of details.fields) pushItem(item);
    } else if (isPlainObject(details.fields)) {
      for (const key of Object.keys(details.fields)) push(key);
    }
    if (Array.isArray(details.errors)) {
      for (const item of details.errors) pushItem(item);
    }
    if (Array.isArray(details.issues)) {
      for (const item of details.issues) pushItem(item);
    }
  } else if (Array.isArray(details)) {
    for (const item of details) pushItem(item);
  }

  if (!fields.length) return '';
  const joined = fields.join(', ');
  return joined.length > 240 ? `${joined.slice(0, 237)}...` : joined;
}

function rewriteNestedErrorDetailsPayload(parsed, status) {
  if (!REFUSAL_HTTP_STATUSES.has(status) || !isPlainObject(parsed) || !isPlainObject(parsed.error)) return false;
  if (typeof parsed.error.code !== 'string' || !parsed.error.code.trim()) return false;
  const nestedDetails =
    parsed.error.details !== undefined && parsed.error.details !== null
      ? parsed.error.details
      : parsed.error.fields !== undefined && parsed.error.fields !== null
        ? { fields: parsed.error.fields }
        : null;
  let mutated = false;
  if (parsed.details === undefined && nestedDetails !== null) {
    parsed.details = nestedDetails;
    mutated = true;
  }
  if (!(typeof parsed.error.section === 'string' && parsed.error.section.trim())) {
    const fieldSummary = extractValidationFieldSummary(parsed.error, nestedDetails);
    if (fieldSummary) {
      parsed.error.section = fieldSummary;
      mutated = true;
    }
  }
  return mutated;
}

function buildAdmittedUnavailableFix({ cwd, promptArg, ports }) {
  const root = repoTopRoot(cwd);
  let promptRel = String(promptArg ?? '').replace(/\\/g, '/').replace(/^(?:\.\/)+/, '');
  let setupId = null;
  let storySlug = null;

  if (root) {
    try {
      const realRoot = realpathSync(root);
      const absPrompt = resolve(cwd, promptArg);
      const rel = relative(realRoot, realishPath(absPrompt)).split(sep).join('/');
      if (rel && !rel.startsWith('../') && rel !== '..') promptRel = rel;

      const candidateNames = [];
      try {
        const promptText = initialReadFileSync(join(realRoot, promptRel), 'utf8');
        const heading = promptText.match(/^#\s+(.+?)\s*$/m)?.[1]?.replace(/^`([^`]+)`$/, '$1');
        if (heading && /^[A-Za-z][A-Za-z0-9._-]{0,63}$/.test(heading)) candidateNames.push(heading);
      } catch { /* ignore */ }
      const runBase = join(realRoot, '.pdd', 'run');
      if (candidateNames.length === 0) {
        try {
          for (const entry of fs.readdirSync(runBase)) candidateNames.push(entry);
        } catch { /* ignore */ }
      }
      for (const name of candidateNames) {
        try {
          const folder = join(runBase, name);
          const sessionPath = join(folder, 'session.json');
          const lastPath = join(folder, 'last.json');
          const lastStat = initialLstatSync(lastPath);
          if (lastStat.isSymbolicLink() || !lastStat.isFile()) continue;
          if (initialLstatSync(sessionPath).isFile()) {
            const session = JSON.parse(initialReadFileSync(sessionPath, 'utf8'));
            if (session?.prompt && session.prompt !== promptRel) continue;
          }
          const last = JSON.parse(initialReadFileSync(lastPath, 'utf8'));
          if (typeof last?.setupId === 'string' && UUID_VALUE_RE.test(last.setupId)) {
            setupId = last.setupId;
            break;
          }
        } catch { /* try next */ }
      }

      try {
        const found = findTests({ root: realRoot }, ports);
        const matches = [...new Set(
          (found?.tests ?? [])
            .filter(item => Array.isArray(item?.doc?.steps) && item.doc.steps.some(step => step?.entry_path === promptRel))
            .map(item => item.story)
            .filter(Boolean),
        )].sort();
        if (matches.length >= 1) storySlug = matches[0];
      } catch { /* keep generic <STORY> fallback */ }
    } catch { /* keep generic fallback */ }
  }

  const storyTarget = storySlug ?? '<STORY>';
  const readHint = setupId ? ` Read the setup result with: pdd test --read ${setupId}.` : '';
  return `Fix: Run pdd ${storyTarget} --cli (or pdd ${promptArg} --cli) for this prompt.${readHint}`;
}

function wrapDirectProgramAdmittedFallbackStream(baseStderr, { cwd, promptArg, ports }) {
  if (!baseStderr || typeof baseStderr.write !== 'function') return baseStderr;
  let sawAdmittedUnavailable = false;
  return Object.assign(Object.create(baseStderr), {
    ...(baseStderr.isTTY !== undefined ? { isTTY: baseStderr.isTTY } : {}),
    write(chunk, ...rest) {
      const text =
        typeof chunk === 'string'
          ? chunk
          : Buffer.isBuffer(chunk) || chunk instanceof Uint8Array
            ? Buffer.from(chunk).toString('utf8')
            : String(chunk);
      if (text.includes('admitted-interface-unavailable')) sawAdmittedUnavailable = true;
      if (sawAdmittedUnavailable && text.includes('Fix: Read the saved setup result')) {
        const replacement = buildAdmittedUnavailableFix({ cwd, promptArg, ports });
        const rewritten = text.replace(
          /Fix: Read the saved setup result[^\n]*/,
          replacement,
        );
        return baseStderr.write(rewritten, ...rest);
      }
      return baseStderr.write(chunk, ...rest);
    },
  });
}

function wrapFetchForLegacyCriteriaDiagnostic(baseFetch, cwd, ports) {
  if (typeof baseFetch !== 'function' || baseFetch.__pddLegacyCriteriaWrapped) return baseFetch;
  const wrapped = async (url, init) => {
    const res = await baseFetch(url, init);
    if (!res || typeof res.clone !== 'function') return res;
    const contentType = String(res.headers?.get?.('content-type') ?? '');
    if (contentType && !contentType.includes('json')) return res;
    const isRefusalStatus = REFUSAL_HTTP_STATUSES.has(res.status);
    let bodyText;
    try {
      bodyText = await res.clone().text();
    } catch {
      return res;
    }
    if (!bodyText) return res;
    const hasLegacyMismatch = bodyText.includes('story-criterion-mismatch');
    if (!hasLegacyMismatch && !isRefusalStatus) return res;
    let parsed;
    try {
      parsed = JSON.parse(bodyText);
    } catch {
      return res;
    }
    let mutated = false;
    if (isRefusalStatus) {
      mutated = rewriteNestedErrorDetailsPayload(parsed, res.status) || mutated;
    }
    if (hasLegacyMismatch) {
      const activeCwd = cwd ?? scenarioOverlayStorage.getStore()?.cwd ?? process.cwd();
      const root = repoTopRoot(activeCwd);
      if (root) {
        const lookup = buildLegacyCriterionBindingLookup(root, ports);
        mutated = rewriteLegacyCriterionMismatchPayload(parsed, lookup) || mutated;
      }
    }
    if (!mutated) return res;
    const headers = new Headers(res.headers);
    headers.delete('content-length');
    headers.delete('content-encoding');
    return new Response(JSON.stringify(parsed), {
      status: res.status,
      statusText: res.statusText,
      headers,
    });
  };
  Object.defineProperty(wrapped, '__pddLegacyCriteriaWrapped', { value: true });
  return wrapped;
}

function sleepWithSignal(ms, signal) {
  return new Promise(done => {
    if (signal?.aborted || ms <= 0) {
      done();
      return;
    }
    const finish = () => {
      clearTimeout(timer);
      signal?.removeEventListener('abort', finish);
      done();
    };
    const timer = setTimeout(finish, ms);
    signal?.addEventListener('abort', finish, { once: true });
  });
}

/** Honor 429/5xx/Retry-After floor without setting pollMs (preserving 1.1.1 native SSE, Prefer: wait, and adaptivePollMs). */
function attachRunCheckThrottleBackoff(merged, rawPorts) {
  if (rawPorts?.pollMs !== undefined || rawPorts?.sleep !== undefined || typeof merged.fetch !== 'function') return;
  let backoffFloorMs = 0;
  merged.sleep = (ms, signal) => {
    const waitMs = backoffFloorMs > 0 ? Math.max(Number(ms) || 0, backoffFloorMs) : Number(ms) || 0;
    backoffFloorMs = 0;
    return sleepWithSignal(waitMs, signal);
  };
  const wrappedFetch = merged.fetch;
  const observedFetch = async (url, init) => {
    let res;
    try {
      res = await wrappedFetch(url, init);
    } catch (err) {
      backoffFloorMs = 1000;
      throw err;
    }
    const status = Number(res?.status ?? 0);
    const retryAfterSec = Number(res?.headers?.get?.('retry-after'));
    if (status === 429 || status >= 500 || (Number.isFinite(retryAfterSec) && retryAfterSec > 0)) {
      backoffFloorMs = Number.isFinite(retryAfterSec) && retryAfterSec > 0 ? Math.min(300_000, Math.round(retryAfterSec * 1000)) : 1000;
    }
    return res;
  };
  if (wrappedFetch.__pddLegacyCriteriaWrapped) {
    Object.defineProperty(observedFetch, '__pddLegacyCriteriaWrapped', { value: true });
  }
  merged.fetch = observedFetch;
}

function seamRuntimePorts(ports = {}, { cwd = null, wrapStdout = true } = {}) {
  const exit = hostExit();
  const baseFetch = ports.fetch ?? globalThis.fetch;
  const merged = withPortDefaults(seamSelectionPorts(ports), {
    exitFor: exit.exitFor,
    exitCodeFor: exit.exitCodeFor,
    promptTestsLabel: PROMPT_TESTS_LABEL,
  });
  if (merged.readTryOwner === undefined || merged.readTryOwner === null) {
    merged.readTryOwner = (ownerInput = {}, ownerPorts = {}) => {
      const effectivePorts = withPortDefaults(ownerPorts, merged);
      effectivePorts.files = wrapCaseFilesForShortJson(effectivePorts.files, effectivePorts);
      return runWithScenarioOverlay(
        ownerInput?.cwd ?? cwd ?? process.cwd(),
        effectivePorts,
        () => runtimeReadTryOwner(ownerInput, effectivePorts),
      );
    };
  }
  if (typeof baseFetch === 'function') {
    merged.fetch = wrapFetchForLegacyCriteriaDiagnostic(baseFetch, cwd, merged);
  }
  if (wrapStdout && merged.stdout) merged.stdout = normalizeHintStream(merged.stdout, 'stdout');
  if (merged.stderr) merged.stderr = normalizeHintStream(merged.stderr, 'stderr');
  return merged;
}

function withEligibilityDefault(ports = {}, defaultEligibility) {
  const chosen = ports.evidenceEligibility ?? ports.readEvidenceEligibility ?? defaultEligibility;
  return {
    ...ports,
    evidenceEligibility: chosen,
    readEvidenceEligibility: chosen,
  };
}

function resolveWorkflowBaseSha({ root, env = process.env, allRunsPort } = {}) {
  if (!root) return null;
  const readAllRuns = allRunsPort ?? lazyAllRuns;
  let realRoot;
  try {
    realRoot = realpathSync(root);
  } catch {
    return null;
  }
  const matching = readAllRuns({ cancelled: true }, { env }).filter(run => {
    try {
      return realpathSync(run.root) === realRoot;
    } catch {
      return false;
    }
  });
  return matching.length === 1 && /^[a-f0-9]{40}$/.test(matching[0].baseSha ?? '') ? matching[0].baseSha : null;
}

export function isStoryPath(...args) {
  return hostSelection().isStoryPath(...args);
}

export function hasAcceptance(...args) {
  return hostSelection().hasAcceptance(...args);
}

export function expectedTestPath(...args) {
  return hostSelection().expectedTestPath(...args);
}

export function matchTests(...args) {
  return hostSelection().matchTests(...args);
}

export function orphanSummary(...args) {
  return hostSelection().orphanSummary(...args);
}

export function storyCriteria(source) {
  return hostScenarioCompiler().extractStoryCriteria(source);
}

const STORY_STEP_LIMIT = 15;
const STORY_LINE_LIMIT = 1000;

function countTextLines(text) {
  if (typeof text !== 'string' || !text.length) return 0;
  const trimmed = text.replace(/\r?\n$/, '');
  return trimmed ? trimmed.split(/\r?\n/).length : 0;
}

function formatPreflightOverlayText(exactDoc, rawText, compiler) {
  const compact = compiler.stringifyExactScenarioJson(exactDoc);
  const rawLines = Math.max(1, countTextLines(rawText));
  return `${compact}${'\n'.repeat(rawLines)}`;
}

function rawShortStoryComplexityWarning({ path, storyPath, doc }, rawLines) {
  if (!doc || typeof doc !== 'object' || Array.isArray(doc)) return null;
  const steps = Array.isArray(doc.steps) ? doc.steps.length : 0;
  const lines = Number.isInteger(rawLines) ? rawLines : 0;
  const reasons = [];
  if (steps > STORY_STEP_LIMIT) reasons.push(`${steps} scenario steps (limit: ${STORY_STEP_LIMIT})`);
  if (lines > STORY_LINE_LIMIT) reasons.push(`${lines} lines (limit: ${STORY_LINE_LIMIT})`);
  if (!reasons.length) return null;
  const storyLabel = storyPath ?? (typeof doc.story_path === 'string' && doc.story_path.trim() ? doc.story_path.trim() : null) ?? path;
  return `Warning: oversized Story: ${storyLabel} (${path}) has ${reasons.join(' and ')}. Keep prompt scenarios focused on policy and authority boundaries and move multi-step state-machine or wire-protocol sequences to native tests (see the pdd skill references stories.md and verification.md, or run pdd help prompting).`;
}

function enrichFoundWithCompiledScenarios(found, readText) {
  if (!found || !Array.isArray(found.tests) || !found.root) return found;
  const compiler = hostScenarioCompiler();
  let anyCompiled = false;
  const compiledTests = found.tests.map(test => {
    if (test.error || !test.doc || typeof test.doc !== 'object' || Array.isArray(test.doc)) return test;
    let rawText;
    try {
      rawText = readText(test.path);
    } catch {
      return test;
    }
    if (typeof rawText !== 'string') return test;
    let rawParsed;
    try {
      rawParsed = compiler.parseExactScenarioJson(rawText);
    } catch {
      return test;
    }
    if (!compiler.needsScenarioCompile(rawParsed)) return test;
    const targetStoryPath = typeof rawParsed.story_path === 'string' && rawParsed.story_path
      ? rawParsed.story_path
      : test.storyPath;
    let storySource = test.storySource ?? null;
    if (storySource == null && typeof targetStoryPath === 'string' && targetStoryPath && (!found.visible || found.visible.has(targetStoryPath))) {
      try {
        storySource = readText(targetStoryPath);
      } catch {
        storySource = null;
      }
    }
    const compiled = compiler.compileScenarioText(rawText, {
      path: test.path,
      storyPath: test.storyPath,
      storySource,
    });
    if (compiled.refusal) {
      anyCompiled = true;
      const item = {
        ...test,
        error: `${test.path}: ${compiled.refusal.section}: ${compiled.refusal.message}`,
      };
      Object.defineProperty(item, 'rawDoc', { value: test.rawDoc ?? test.doc });
      Object.defineProperty(item, 'shortRefusal', { value: compiled.refusal });
      return item;
    }
    if (!compiled.changed) return test;
    anyCompiled = true;
    const rawLineCount = countTextLines(rawText);
    const preflightText = formatPreflightOverlayText(compiled.exactDoc ?? compiled.doc, rawText, compiler);
    const item = { ...test, doc: compiled.doc };
    Object.defineProperty(item, 'rawDoc', { value: compiled.doc });
    Object.defineProperty(item, 'compiledText', { value: compiled.text });
    Object.defineProperty(item, 'compiledPreflightText', { value: preflightText });
    Object.defineProperty(item, 'rawLineCount', { value: rawLineCount });
    if (Object.hasOwn(rawParsed, 'schema_version') && rawParsed.schema_version !== TEST_SCHEMA) {
      Object.defineProperty(item, 'rawHadNonV1Schema', { value: true });
    }
    if (Array.isArray(compiled.warnings) && compiled.warnings.length > 0) {
      Object.defineProperty(item, 'shortWarnings', { value: compiled.warnings });
    }
    if (storySource !== null && storySource !== undefined) {
      Object.defineProperty(item, 'storySource', { value: storySource });
    }
    return item;
  });
  if (!anyCompiled) return found;
  const next = { ...found, tests: compiledTests };
  if (found.workspace !== undefined) Object.defineProperty(next, 'workspace', { value: found.workspace });
  return next;
}

export function findTests(input, ports = {}) {
  const selectionPorts = seamSelectionPorts(ports);
  if (!ports.matchTests && typeof input?.root === 'string' && input.root) {
    const baseMatchTests = selectionPorts.matchTests;
    selectionPorts.matchTests = (storyPaths, files) => baseMatchTests(storyPaths, files, { root: input.root });
  }
  const found = rawFindTests(input, selectionPorts);
  if (!found || !Array.isArray(found.tests) || !found.root) return found;
  return enrichFoundWithCompiledScenarios(found, relPath => initialReadFileSync(join(found.root, relPath), 'utf8'));
}

function buildScenarioOverlay(root, ports = {}, { preserveRawLineCount = false } = {}) {
  if (typeof root !== 'string' || !root) return null;
  let found;
  try {
    found = findTests({ root, excludeFixtureProjects: false }, ports);
  } catch {
    return null;
  }
  let realRoot = null;
  try {
    realRoot = realpathSync(root);
  } catch {
    realRoot = null;
  }
  const overlay = new Map();
  for (const test of found?.tests ?? []) {
    const overlayText = preserveRawLineCount ? (test?.compiledPreflightText ?? test?.compiledText) : test?.compiledText;
    if (test.error || typeof overlayText !== 'string') continue;
    overlay.set(resolve(root, test.path), overlayText);
    if (realRoot) overlay.set(join(realRoot, test.path), overlayText);
  }
  return overlay.size ? overlay : null;
}

export function preflight(input) {
  if (!input?.root) return rawPreflight(input);
  const directTests = Array.isArray(input.selected) ? input.selected : input.found?.tests;
  if (Array.isArray(directTests)) {
    const map = new Map();
    let realRoot = null;
    try {
      realRoot = realpathSync(input.root);
    } catch {
      realRoot = null;
    }
    for (const test of directTests) {
      const overlayText = test?.compiledPreflightText ?? test?.compiledText;
      if (test && !test.error && typeof overlayText === 'string') {
        map.set(resolve(input.root, test.path), overlayText);
        if (realRoot) map.set(join(realRoot, test.path), overlayText);
      }
    }
    if (map.size === 0) return rawPreflight(input);
    return withScenarioOverlay({ root: input.root, map }, () => rawPreflight(input));
  }
  return withScenarioOverlay({ root: input.root, map: undefined }, () => rawPreflight(input));
}

function scanStoryAndTestPathsOnDisk(root) {
  const names = [];
  let realRoot;
  try {
    realRoot = realpathSync(root);
  } catch {
    return names;
  }
  const visitedDirs = new Set([realRoot]);
  const walk = (absDir, relPrefix, inStoryDir, inTestDir) => {
    let entries;
    try {
      entries = fs.readdirSync(absDir, { withFileTypes: true });
    } catch {
      return;
    }
    for (const ent of entries) {
      if (ent.name.startsWith('.') || ent.name === 'node_modules') continue;
      const rel = relPrefix ? `${relPrefix}/${ent.name}` : ent.name;
      const abs = join(absDir, ent.name);
      if (ent.isDirectory()) {
        walk(abs, rel, inStoryDir || ent.name === 'user_stories', inTestDir || ent.name === 'test' || ent.name === 'tests');
      } else if (ent.isFile()) {
        if ((inStoryDir && ent.name.endsWith('.md')) || (inTestDir && ent.name.endsWith('.json'))) {
          names.push(rel);
        }
      } else if (ent.isSymbolicLink()) {
        try {
          const realTarget = realpathSync(abs);
          if (realTarget !== realRoot && !realTarget.startsWith(realRoot + sep)) continue;
          const st = fs.statSync(realTarget);
          if (st.isDirectory() && !visitedDirs.has(realTarget)) {
            visitedDirs.add(realTarget);
            walk(
              realTarget,
              rel,
              inStoryDir || ent.name === 'user_stories',
              inTestDir || ent.name === 'test' || ent.name === 'tests',
            );
          } else if (st.isFile()) {
            if ((inStoryDir && ent.name.endsWith('.md')) || (inTestDir && ent.name.endsWith('.json'))) {
              names.push(rel);
            }
          }
        } catch {
          // Ignore broken or outside-root links here; strict captureSource enforces link rules on selected files.
        }
      }
    }
  };
  walk(realRoot, '', false, false);
  return names;
}

function visibleStoryAndTestPaths(root, { excludeFixtureProjects = false } = {}) {
  try {
    return [...discoveryVisibleFiles({ root, excludeFixtureProjects })];
  } catch (err) {
    if (err?.code?.startsWith?.('workspace-')) return [];
    return scanStoryAndTestPathsOnDisk(root);
  }
}

function captureWithScenarioCompile(runCapture, root, options, selPorts) {
  const callerPrepare = options?.prepareSource;
  const compiledDiskBytes = new Map();
  const siblingOverlayMap = new Map();
  const explicitRequested = Array.isArray(options?.tests) ? new Set(options.tests) : null;
  let realRoot = null;
  try {
    realRoot = realpathSync(root);
  } catch {
    realRoot = null;
  }

  const mergedPrepare = prepPorts => {
    const emptyTestsSelection = explicitRequested !== null && explicitRequested.size === 0;
    const precompiledByPath = new Map();
    const precompiledSelectedByPath = new Map();

    if (!emptyTestsSelection) {
      const excludeFixtureProjects = options?.excludeFixtureProjects ?? (options?.tests === undefined);
      const scanned = scanStoryAndTestPathsOnDisk(root).filter(p => {
        try {
          return Boolean(prepPorts.statFile(p)?.exists);
        } catch {
          return false;
        }
      });
      let names;
      try {
        names = scanned.length ? [...discoveryVisibleFiles({ root, files: scanned, excludeFixtureProjects })] : [];
      } catch (err) {
        names = err?.code?.startsWith?.('workspace-') ? [] : scanned;
      }
      if (names.length) {
        const storyPaths = names.filter(p => selPorts.isStoryPath(p));
        const matched = selPorts.matchTests(storyPaths, names).tests.filter(t => !t.problem);
        let candidates;
        if (explicitRequested !== null) {
          const selectedStories = new Set(
            matched
              .filter(
                t =>
                  (t.files ?? [t.path]).some(f => explicitRequested.has(f)) ||
                  explicitRequested.has(t.path) ||
                  (t.storyPath && explicitRequested.has(t.storyPath)),
              )
              .map(t => t.storyPath)
              .filter(Boolean),
          );
          candidates = matched.filter(
            t => explicitRequested.has(t.path) || (t.storyPath && selectedStories.has(t.storyPath)),
          );
        } else {
          candidates = matched;
        }

        const compiler = hostScenarioCompiler();
        for (const entry of candidates) {
          for (const testPath of entry.files ?? [entry.path]) {
            let probeText;
            try {
              const full = realpathSync(join(root, testPath));
              const checkRoot = realRoot ?? realpathSync(root);
              if (full !== checkRoot && !full.startsWith(checkRoot + sep)) continue;
              probeText = initialReadFileSync(full, 'utf8');
            } catch {
              continue;
            }
            let probeParsed;
            try {
              probeParsed = compiler.parseExactScenarioJson(probeText);
            } catch {
              continue;
            }
            if (!compiler.needsScenarioCompile(probeParsed)) continue;

            let rawBuf;
            try {
              if (!prepPorts.statFile(testPath, { presenceOnly: true })?.exists) continue;
              rawBuf = prepPorts.readFile(testPath);
            } catch {
              continue;
            }
            const rawText = rawBuf.toString('utf8');
            let rawParsed;
            try {
              rawParsed = compiler.parseExactScenarioJson(rawText);
            } catch {
              continue;
            }
            if (!compiler.needsScenarioCompile(rawParsed)) continue;
            const targetStoryPath = typeof rawParsed.story_path === 'string' && rawParsed.story_path
              ? rawParsed.story_path
              : entry.storyPath;
            let storySource = null;
            if (typeof targetStoryPath === 'string' && targetStoryPath) {
              try {
                if (prepPorts.statFile(targetStoryPath, { presenceOnly: true })?.exists) {
                  storySource = prepPorts.readFile(targetStoryPath).toString('utf8');
                }
              } catch {
                storySource = null;
              }
            }
            const compiled = compiler.compileScenarioText(rawText, {
              path: testPath,
              storyPath: entry.storyPath,
              storySource,
            });
            const isExplicitlySelected =
              explicitRequested === null ||
              explicitRequested.has(testPath) ||
              Boolean(entry.storyPath && explicitRequested.has(entry.storyPath));
            if (compiled.refusal) {
              if (isExplicitlySelected) {
                throw Object.assign(
                  new PreflightError(4, `${testPath}: ${compiled.refusal.section}: ${compiled.refusal.message}`),
                  { code: compiled.refusal.code, section: compiled.refusal.section },
                );
              }
              continue;
            }
            if (compiled.changed) {
              const item = {
                diskBuf: rawBuf,
                compiledBuf: Buffer.from(compiled.text, 'utf8'),
                compiledText: compiled.text,
              };
              precompiledByPath.set(testPath, item);
              if (isExplicitlySelected) {
                precompiledSelectedByPath.set(testPath, item);
              } else {
                compiledDiskBytes.set(testPath, rawBuf);
                siblingOverlayMap.set(resolve(root, testPath), compiled.text);
                if (realRoot) siblingOverlayMap.set(join(realRoot, testPath), compiled.text);
              }
            }
          }
        }
      }
    }

    const wrappedPrepPorts =
      callerPrepare !== undefined && precompiledByPath.size > 0
        ? {
            ...prepPorts,
            readFile(p, ...rest) {
              if (precompiledByPath.has(p)) {
                const entry = precompiledByPath.get(p);
                compiledDiskBytes.set(p, entry.diskBuf);
                return Buffer.from(entry.compiledBuf);
              }
              return prepPorts.readFile(p, ...rest);
            },
          }
        : prepPorts;

    const callerItems = callerPrepare !== undefined ? callerPrepare(wrappedPrepPorts) : [];
    if (!Array.isArray(callerItems) || precompiledSelectedByPath.size === 0) return callerItems;

    const callerSet = new Set(
      callerItems.map(item => (item && typeof item.path === 'string' ? item.path : null)).filter(Boolean),
    );
    const extraItems = [];
    for (const [testPath, entry] of precompiledSelectedByPath.entries()) {
      if (callerSet.has(testPath)) continue;
      compiledDiskBytes.set(testPath, entry.diskBuf);
      extraItems.push({ path: testPath, bytes: entry.compiledBuf });
    }
    return extraItems.length ? [...callerItems, ...extraItems] : callerItems;
  };

  const nextOptions = options === undefined
    ? { prepareSource: mergedPrepare }
    : { ...options, prepareSource: mergedPrepare };

  const captured = withScenarioOverlay(
    { map: siblingOverlayMap, interceptFd: true },
    () => runCapture(nextOptions),
  );
  if (captured && compiledDiskBytes.size > 0 && captured.source_commit && Array.isArray(captured.dirty_files)) {
    const headBlobs = gitHeadBlobOids(root, captured.source_commit, [...compiledDiskBytes.keys()]);
    const filteredDirty = captured.dirty_files.filter(p => {
      if (!compiledDiskBytes.has(p)) return true;
      const headOid = headBlobs.get(p);
      if (!headOid) return true;
      return gitBlobHash(compiledDiskBytes.get(p), captured.source_commit) !== headOid;
    });
    return {
      ...captured,
      dirty_files: filteredDirty,
      source_dirty: filteredDirty.length > 0,
    };
  }
  return captured;
}

export function captureSource(root, options, ports = {}) {
  const selPorts = seamSelectionPorts(ports);
  return captureWithScenarioCompile(nextOpts => rawCaptureSource(root, nextOpts, selPorts), root, options, selPorts);
}
captureSource.isDefaultCapture = true;

export function fillHashes(input, ports = {}) {
  return rawFillHashes(input, seamSelectionPorts(ports));
}

export function createStrictSourceAccess(root, workspace, ports = {}) {
  const selPorts = seamSelectionPorts(ports);
  const rawAccess = rawCreateStrictSourceAccess(root, workspace, selPorts);
  const wrapStrictFilePort = (rawPort, visSet) => {
    let storyByTest = null;
    const compiledCache = new Map();
    const resolveStoryMap = () => {
      if (storyByTest !== null) return storyByTest;
      storyByTest = new Map();
      const visArr = [...visSet];
      const matched = selPorts.matchTests(visArr.filter(p => selPorts.isStoryPath(p)), visArr).tests.filter(t => !t.problem);
      for (const entry of matched) {
        for (const testPath of entry.files ?? [entry.path]) {
          if (entry.storyPath) storyByTest.set(testPath, entry.storyPath);
        }
      }
      return storyByTest;
    };
    const maybeCompile = path => {
      if (typeof path !== 'string' || !path.endsWith('.json')) return null;
      const parts = path.split('/').slice(0, -1);
      if (!parts.some(part => part === 'test' || part === 'tests')) return null;
      if (compiledCache.has(path)) return compiledCache.get(path);
      compiledCache.set(path, null);
      let rawText;
      try {
        rawText = rawPort.read({ path }).content;
      } catch {
        return null;
      }
      const compiler = hostScenarioCompiler();
      let parsed;
      try {
        parsed = compiler.parseExactScenarioJson(rawText);
      } catch {
        return null;
      }
      if (!compiler.needsScenarioCompile(parsed)) return null;
      const storyMap = resolveStoryMap();
      const inferredStory = storyMap.get(path) ?? null;
      const targetStoryPath = typeof parsed.story_path === 'string' && parsed.story_path ? parsed.story_path : inferredStory;
      let storySource = null;
      if (typeof targetStoryPath === 'string' && targetStoryPath && visSet.has(targetStoryPath)) {
        try {
          storySource = rawPort.read({ path: targetStoryPath }).content;
        } catch {
          storySource = null;
        }
      }
      const compiled = compiler.compileScenarioText(rawText, {
        path,
        storyPath: inferredStory,
        storySource,
      });
      if (compiled.refusal || !compiled.changed) return null;
      const entry = { text: compiled.text, size: Buffer.byteLength(compiled.text, 'utf8') };
      compiledCache.set(path, entry);
      return entry;
    };
    return {
      ...rawPort,
      stat(arg) {
        const base = rawPort.stat(arg);
        if (!base?.exists) return base;
        const compiled = maybeCompile(arg?.path);
        return compiled ? { ...base, size: compiled.size } : base;
      },
      read(arg) {
        const raw = rawPort.read(arg);
        const compiled = maybeCompile(arg?.path);
        return compiled ? { ...raw, content: compiled.text } : raw;
      },
    };
  };
  return {
    sourceFilePort(visible) {
      const visSet = visible instanceof Set ? visible : new Set(visible ?? gitFiles(root));
      return wrapStrictFilePort(rawAccess.sourceFilePort(visSet), visSet);
    },
    findTests(opts = {}) {
      const rawFound = rawAccess.findTests(opts);
      if (!rawFound || !Array.isArray(rawFound.tests) || !rawFound.root) return rawFound;
      let strictPort = null;
      const getPort = () => (strictPort ??= rawAccess.sourceFilePort(rawFound.visible));
      return enrichFoundWithCompiledScenarios(rawFound, relPath => getPort().read({ path: relPath }).content);
    },
    captureSource(opts = {}) {
      return captureWithScenarioCompile(nextOpts => rawAccess.captureSource(nextOpts), root, opts, selPorts);
    },
  };
}

export function sharedSourceFiles(root, visible, options = {}, ports = {}) {
  const { resolveOwners } = hostFileOwner();
  return rawSharedSourceFiles(root, visible, options, withPortDefaults(seamSelectionPorts(ports), { resolveOwners }));
}

export function selectTests(found, words, options = {}) {
  return hostSelection().selectTests(found, words, {
    ...options,
    captureSource: options?.captureSource ?? captureSource,
  });
}

export function whyNoTests(root, visible, found, ports = {}) {
  return hostSelection().whyNoTests(
    root,
    visible,
    found,
    withPortDefaults(ports, {
      allowsPath: (r, p) => allowsRuntimePath(loadPreflightWorkspacePolicy({ root: r }), p),
      discoverTests: (r, files) => findTests({ root: r, files }),
    }),
  );
}

export function exitFor(value) {
  return hostExit().exitFor(value);
}

export function outcomeExitCode(outcomes, options, ports = {}) {
  return hostExit().outcomeExitCode(outcomes, options, withPortDefaults(ports, { outcomeOverall }));
}

export const exitCodeFor = outcomeExitCode;

export function summaryLine(rows, story = null, ports = {}) {
  return rawSummaryLine(rows, story, withPortDefaults(ports, { promptTestsLabel: PROMPT_TESTS_LABEL }));
}

export function storyLines(rows, ports = {}) {
  return rawStoryLines(rows, withPortDefaults(ports, { promptTestsLabel: PROMPT_TESTS_LABEL }));
}

export function renderJson(input, ports = {}) {
  return normalizeRuntimeHints(rawRenderJson(input, withPortDefaults(ports, { promptTestsLabel: PROMPT_TESTS_LABEL })));
}

export function renderText(input, ports = {}) {
  return normalizeRuntimeHints(rawRenderText(input, withPortDefaults(ports, { promptTestsLabel: PROMPT_TESTS_LABEL })));
}

/** Format a local-lint story-criterion-mismatch diagnostic for stale or mismatched explicit criteria. */
function formatLocalCriteriaWarning(testPath, storyPath, classification) {
  if (classification.kind === 'stale-content-id') {
    return `${testPath}: story-criterion-mismatch: criterion ${JSON.stringify(classification.criterionId)} has a stale content-bound ID after ${storyPath} changed. Review ${storyPath} and update ${testPath} before rebinding.`;
  }
  if (classification.kind === 'text-mismatch') {
    return `${testPath}: story-criterion-mismatch: ${classification.difference}`;
  }
  if (classification.kind === 'duplicate-criterion') {
    return `${testPath}: story-criterion-mismatch: duplicate criterion ${JSON.stringify(classification.criterionId)} in ${testPath}.`;
  }
  return null;
}

function lintShortScenarioFiles(
  root,
  ports = {},
  { checkCriteriaBindings = false, includeRawComplexity = true, tests = undefined, words = [], cwd = null } = {},
) {
  if (typeof root !== 'string' || !root) return [];
  try {
    const rawWords = Array.isArray(words) ? words : [];
    const found = findTests({ root, excludeFixtureProjects: rawWords.length === 0 && tests === undefined }, ports);
    let scopedTests = found?.tests ?? [];
    if (Array.isArray(tests)) {
      const wanted = new Set(
        tests
          .map(entry => (typeof entry === 'string' ? entry : entry?.path))
          .filter(p => typeof p === 'string' && p.length > 0)
          .map(p => p.replace(/^\.\//, '')),
      );
      scopedTests = wanted.size > 0 ? scopedTests.filter(test => wanted.has(test.path)) : [];
    } else if (rawWords.length > 0) {
      const normalized = normalizeSelectionWords(rawWords, cwd ?? root, root, found);
      if (normalized.every(word => word.endsWith('.prompt.md') && found?.visible?.has(word))) {
        scopedTests = [];
      } else {
        const selection = selectTests(found, normalized);
        scopedTests = selection?.selected ?? [];
      }
    }
    const warnings = [];
    for (const test of scopedTests) {
      if (test.shortRefusal && typeof test.error === 'string' && test.error.length > 0) {
        warnings.push(test.error);
      }
      if (includeRawComplexity && !test.shortRefusal && test.rawHadNonV1Schema) {
        const complexityWarning = rawShortStoryComplexityWarning(test, test.rawLineCount);
        if (complexityWarning) warnings.push(complexityWarning);
      }
      if (Array.isArray(test.shortWarnings)) {
        for (const warning of test.shortWarnings) {
          if (typeof warning?.message === 'string' && warning.message.length > 0) {
            warnings.push(warning.message);
          }
        }
      }
    }
    if (!checkCriteriaBindings) return warnings;

    let realRoot;
    try {
      realRoot = realpathSync(root);
    } catch {
      return warnings;
    }
    const compiler = hostScenarioCompiler();
    const seen = new Set();
    for (const test of scopedTests) {
      if (test.shortRefusal) continue;
      for (const testPath of Array.isArray(test.files) && test.files.length ? test.files : [test.path]) {
        if (!testPath || seen.has(testPath)) continue;
        seen.add(testPath);
        let rawText;
        let parsed;
        try {
          const full = realpathSync(join(realRoot, testPath));
          if (full !== realRoot && !full.startsWith(realRoot + sep)) continue;
          rawText = initialReadFileSync(full, 'utf8');
          parsed = compiler.parseExactScenarioJson(rawText);
        } catch {
          continue;
        }
        const effectiveStoryPath =
          typeof parsed?.story_path === 'string' && parsed.story_path ? parsed.story_path : test.storyPath;
        if (!effectiveStoryPath) continue;
        let storySource;
        try {
          const fullStory = realpathSync(join(realRoot, effectiveStoryPath));
          if (fullStory !== realRoot && !fullStory.startsWith(realRoot + sep)) continue;
          storySource = initialReadFileSync(fullStory, 'utf8');
        } catch {
          continue;
        }
        const classification = compiler.classifyExplicitCriteriaBinding(parsed, {
          storyPath: effectiveStoryPath,
          storySource,
          allowSubset: true,
        });
        const msg = formatLocalCriteriaWarning(testPath, effectiveStoryPath, classification);
        if (msg) warnings.push(msg);
      }
    }
    return warnings;
  } catch {
    return [];
  }
}

function normalizeSelectionWords(rawWords, cwd, root, found) {
  let realCwd = cwd;
  let realRoot = root;
  try {
    realCwd = realpathSync(cwd);
    realRoot = realpathSync(root);
  } catch {}
  return rawWords.map(word => {
    if (typeof word !== 'string' || !word) return word;
    const abs = resolve(realCwd, word);
    const rel = relative(realRoot, abs).split(sep).join('/');
    const inside = rel !== '..' && !rel.startsWith('../');
    let isDir = false;
    try {
      isDir = inside && fs.statSync(abs).isDirectory();
    } catch {}
    return inside && (found.visible?.has(rel) || isDir) ? (rel || '.') : word;
  });
}

/** Resolve a repo-relative regular file path, refusing symlinks on any path segment or escapes outside realRoot. */
function resolveWritableRepoFile(realRoot, relPath) {
  if (typeof relPath !== 'string' || !relPath || relPath.startsWith('/') || relPath.includes('\0')) {
    throw new Error('Test file path must be a safe repository-relative path.');
  }
  const parts = relPath.split(/[\\/]+/).filter(Boolean);
  if (!parts.length || parts.some(part => part === '.' || part === '..')) {
    throw new Error('Test file resolves outside repository root.');
  }
  let cur = realRoot;
  for (const part of parts) {
    cur = join(cur, part);
    const st = fs.lstatSync(cur);
    if (st.isSymbolicLink()) {
      throw new Error('Symlink test file cannot be overwritten in place.');
    }
  }
  const finalStat = fs.lstatSync(cur);
  if (!finalStat.isFile()) {
    throw new Error('Test file is not a regular file.');
  }
  const resolved = realpathSync(cur);
  if (resolved !== cur || (resolved !== realRoot && !resolved.startsWith(realRoot + sep))) {
    throw new Error('Test file resolves outside repository root.');
  }
  return resolved;
}

/** Write UTF-8 content atomically via a unique sibling temp file and rename. */
function writeFileAtomically(fullPath, content) {
  const tmpPath = join(dirname(fullPath), `.${basename(fullPath)}.pdd-tmp-${process.pid}-${randomUUID()}`);
  try {
    fs.writeFileSync(tmpPath, content, { encoding: 'utf8', flag: 'wx' });
    fs.renameSync(tmpPath, fullPath);
  } catch (err) {
    try {
      fs.unlinkSync(tmpPath);
    } catch {}
    throw err;
  }
}

function runEmitV1(input = {}, ports = {}) {
  const stdout = ports.stdout ?? process.stdout;
  const stderr = ports.stderr ?? process.stderr;
  const options = input?.options ?? {};
  const jsonMode = options['--json'] === true;
  const writeMode = options['--write'] === true;
  const badKey = Object.keys(options).find(key => !['--lint', '--emit-v1', '--write', '--json'].includes(key));
  if (badKey) {
    stderr.write('pdd lint --emit-v1 accepts only --write, --json and Story selections.\n');
    return 2;
  }
  const cwd = input?.cwd ?? process.cwd();
  const root = repoTopRoot(cwd);
  if (!root) {
    stderr.write('No Git project root is available.\n');
    return 2;
  }
  let realRoot = null;
  if (writeMode) {
    try {
      realRoot = realpathSync(root);
    } catch {
      stderr.write('No Git project root is available.\n');
      return 2;
    }
  }
  const rawWords = commandWords(input);
  const found = findTests({ root, excludeFixtureProjects: rawWords.length === 0 }, ports);
  const normalizedWords = normalizeSelectionWords(rawWords, cwd, root, found);
  const selection = selectTests(found, normalizedWords);
  if (selection.unknown?.length || selection.untested?.length || !selection.selected?.length) {
    const missingNames = [...(selection.unknown ?? []), ...(selection.untested ?? [])];
    stderr.write(
      missingNames.length
        ? `No selected Story tests: ${missingNames.join(', ')}\n`
        : 'No selected Story tests.\n',
    );
    return 2;
  }
  const compiler = hostScenarioCompiler();
  const sourcePort = rawCreateStrictSourceAccess(root, found.workspace, seamSelectionPorts(ports)).sourceFilePort(found.visible);
  const errors = [];
  const emitted = [];
  const seenTestPaths = new Set();
  for (const test of selection.selected) {
    if (test.error) {
      errors.push({
        path: test.path,
        story_path: test.storyPath ?? null,
        code: test.shortRefusal?.code ?? 'invalid-scenario',
        section: test.shortRefusal?.section ?? 'document',
        message: test.error,
      });
      continue;
    }
    const filePaths = Array.isArray(test.files) && test.files.length ? test.files : [test.path];
    for (const testPath of filePaths) {
      if (!testPath || seenTestPaths.has(testPath)) continue;
      seenTestPaths.add(testPath);
      if (found.workspace && !allowsRuntimePath(found.workspace, testPath)) {
        errors.push({
          path: testPath,
          story_path: test.storyPath ?? null,
          code: 'workspace-excluded',
          section: 'document',
          message: `${testPath}: excluded by workspace policy.`,
        });
        continue;
      }
      let fullTestPath = null;
      if (writeMode) {
        try {
          fullTestPath = resolveWritableRepoFile(realRoot, testPath);
        } catch (err) {
          errors.push({
            path: testPath,
            story_path: test.storyPath ?? null,
            code: 'unreadable-scenario',
            section: 'document',
            message: `${testPath}: ${err?.message ?? String(err)}`,
          });
          continue;
        }
      }
      let rawText;
      try {
        // Validate strict source access (visibility, workspace policy, size) before reading raw authored bytes.
        const strictEntry = sourcePort.read({ path: testPath });
        rawText = writeMode ? initialReadFileSync(fullTestPath, 'utf8') : strictEntry.content;
      } catch (err) {
        errors.push({
          path: testPath,
          story_path: test.storyPath ?? null,
          code: 'unreadable-scenario',
          section: 'document',
          message: `${testPath}: ${err?.message ?? String(err)}`,
        });
        continue;
      }
      let rawStoryPath = test.storyPath ?? null;
      let explicitStoryPath = null;
      try {
        const parsedRaw = compiler.parseExactScenarioJson(rawText);
        if (typeof parsedRaw?.story_path === 'string' && parsedRaw.story_path) {
          explicitStoryPath = parsedRaw.story_path;
          rawStoryPath = parsedRaw.story_path;
        }
      } catch {}
      let storySource =
        explicitStoryPath && explicitStoryPath !== test.storyPath ? null : (test.storySource ?? null);
      if (storySource === null && typeof rawStoryPath === 'string' && rawStoryPath) {
        try {
          storySource = sourcePort.read({ path: rawStoryPath }).content;
        } catch {
          storySource = null;
        }
      }
      const compiled = compiler.compileScenarioText(rawText, {
        path: testPath,
        storyPath: rawStoryPath,
        storySource,
        space: 2,
      });
      if (compiled.refusal) {
        errors.push({
          path: testPath,
          story_path: rawStoryPath ?? null,
          code: compiled.refusal.code,
          section: compiled.refusal.section,
          message: `${testPath}: ${compiled.refusal.section}: ${compiled.refusal.message}`,
        });
        continue;
      }
      let finalExact = compiled.exactDoc;
      let text = compiler.stringifyExactScenarioJson(finalExact, 2) + '\n';
      let changed = compiled.changed;
      const effectiveStoryPath = rawStoryPath ?? (typeof finalExact?.story_path === 'string' ? finalExact.story_path : null);
      if (storySource === null && typeof effectiveStoryPath === 'string' && effectiveStoryPath) {
        try {
          storySource = sourcePort.read({ path: effectiveStoryPath }).content;
        } catch {
          storySource = null;
        }
      }
      if (writeMode && effectiveStoryPath) {
        if (storySource === null) {
          errors.push({
            path: testPath,
            story_path: effectiveStoryPath,
            code: 'story-missing',
            section: 'story_path',
            message: `${testPath}: story_path: ${effectiveStoryPath} is not a Git-visible file.`,
          });
          continue;
        }
        const hasNumberedCriteria = compiler.numberedStoryCriteria(storySource, { requireHeading: true }).length > 0;
        if (hasNumberedCriteria) {
          const bound = compiler.bindScenarioCriteriaText(text, {
            path: testPath,
            storyPath: effectiveStoryPath,
            storySource,
            space: 2,
          });
          if (bound.refusal) {
            errors.push({
              path: testPath,
              story_path: effectiveStoryPath,
              code: bound.refusal.code,
              section: bound.refusal.section,
              message: `${testPath}: ${bound.refusal.section}: ${bound.refusal.message}`,
            });
            continue;
          }
          if (bound.changed) {
            text = bound.text;
            finalExact = compiler.parseExactScenarioJson(text);
            changed = true;
          }
        } else if (compiler.extractStoryCriteria(storySource).length === 0) {
          errors.push({
            path: testPath,
            story_path: effectiveStoryPath,
            code: 'story-criteria-missing',
            section: 'story_path',
            message: `${testPath}: story_path: ${effectiveStoryPath} has no numbered "## Acceptance criteria" list.`,
          });
          continue;
        }
      }
      emitted.push({
        path: testPath,
        fullPath: fullTestPath,
        story_path: effectiveStoryPath,
        changed,
        written: writeMode && changed && text !== rawText,
        text,
        scenario: finalExact,
        warnings: Array.isArray(compiled.warnings) ? compiled.warnings : [],
      });
    }
  }
  if (errors.length > 0) {
    if (jsonMode) {
      stdout.write(compiler.stringifyExactScenarioJson({ ok: false, ...(writeMode ? { exit_code: 4 } : {}), errors }, 2) + '\n');
    } else {
      for (const err of errors) stderr.write(`${err.message}\n`);
    }
    return 4;
  }
  const allWarnings = emitted.flatMap(item => item.warnings.map(w => w.message));
  if (writeMode) {
    for (const item of emitted) {
      if (!item.written) continue;
      writeFileAtomically(item.fullPath, item.text);
    }
    if (jsonMode) {
      stdout.write(
        compiler.stringifyExactScenarioJson(
          {
            ok: true,
            exit_code: 0,
            wrote: true,
            updated: emitted.filter(item => item.written).map(item => item.path),
            unchanged: emitted.filter(item => !item.written).map(item => item.path),
            warnings: allWarnings,
            files: emitted.map(({ path, story_path, changed, written, warnings }) => ({
              path,
              story_path,
              changed,
              written,
              warnings: warnings.map(w => w.message),
            })),
          },
          2,
        ) + '\n',
      );
      return 0;
    }
    for (const msg of allWarnings) stderr.write(`${msg}\n`);
    for (const item of emitted) {
      if (item.written) {
        stdout.write(`Wrote ${item.path} (prompt-runtime.program-scenario.v1).\n`);
      } else {
        stdout.write(`${item.path}: already canonical prompt-runtime.program-scenario.v1.\n`);
      }
    }
    return 0;
  }
  if (jsonMode) {
    stdout.write(
      compiler.stringifyExactScenarioJson(
        {
          ok: true,
          warnings: allWarnings,
          scenarios: emitted.map(({ path, story_path, changed, warnings, scenario }) => ({
            path,
            story_path,
            changed,
            warnings: warnings.map(w => w.message),
            scenario,
          })),
        },
        2,
      ) + '\n',
    );
    return 0;
  }
  for (const msg of allWarnings) stderr.write(`${msg}\n`);
  if (emitted.length === 1) {
    stdout.write(emitted[0].text);
    return 0;
  }
  stdout.write(compiler.stringifyExactScenarioJson(emitted.map(item => item.scenario), 2) + '\n');
  return 0;
}

function runBindCriteria(input = {}, ports = {}) {
  const stdout = ports.stdout ?? process.stdout;
  const stderr = ports.stderr ?? process.stderr;
  const options = input?.options ?? {};
  const jsonMode = options['--json'] === true;
  const badKey = Object.keys(options).find(key => !['--lint', '--bind-criteria', '--json'].includes(key));
  if (badKey) {
    stderr.write('pdd lint --bind-criteria accepts only --json and Story selections.\n');
    return 2;
  }
  const cwd = input?.cwd ?? process.cwd();
  const root = repoTopRoot(cwd);
  if (!root) {
    stderr.write('No Git project root is available.\n');
    return 2;
  }
  let realRoot;
  try {
    realRoot = realpathSync(root);
  } catch {
    stderr.write('No Git project root is available.\n');
    return 2;
  }

  const rawWords = commandWords(input);
  const found = findTests({ root, excludeFixtureProjects: rawWords.length === 0 }, ports);
  const normalizedWords = normalizeSelectionWords(rawWords, cwd, root, found);
  const selection = selectTests(found, normalizedWords);
  if (selection.unknown?.length || selection.untested?.length || !selection.selected?.length) {
    const missingNames = [...(selection.unknown ?? []), ...(selection.untested ?? [])];
    stderr.write(
      missingNames.length
        ? `No selected Story tests: ${missingNames.join(', ')}\n`
        : 'No selected Story tests.\n',
    );
    return 2;
  }

  const compiler = hostScenarioCompiler();
  const errors = [];
  const plannedWrites = [];
  const seenTestPaths = new Set();

  for (const test of selection.selected) {
    const filePaths = Array.isArray(test.files) && test.files.length ? test.files : [test.path];
    for (const testPath of filePaths) {
      if (seenTestPaths.has(testPath)) continue;
      seenTestPaths.add(testPath);
      if (found.workspace && !allowsRuntimePath(found.workspace, testPath)) {
        errors.push({
          path: testPath,
          story_path: test.storyPath ?? null,
          code: 'workspace-excluded',
          section: 'document',
          message: `${testPath}: excluded by workspace policy.`,
        });
        continue;
      }
      let fullTestPath;
      let rawText;
      try {
        fullTestPath = realpathSync(join(realRoot, testPath));
        if (fullTestPath !== realRoot && !fullTestPath.startsWith(realRoot + sep)) {
          throw new Error('Test file resolves outside repository root.');
        }
        rawText = initialReadFileSync(fullTestPath, 'utf8');
      } catch (err) {
        errors.push({
          path: testPath,
          story_path: test.storyPath ?? null,
          code: 'unreadable-scenario',
          section: 'document',
          message: `${testPath}: ${err?.message ?? String(err)}`,
        });
        continue;
      }

      let targetStoryPath = test.storyPath ?? null;
      try {
        const parsed = compiler.parseExactScenarioJson(rawText);
        if (typeof parsed?.story_path === 'string' && parsed.story_path) {
          targetStoryPath = parsed.story_path;
        }
      } catch {}

      let storySource = null;
      if (typeof targetStoryPath === 'string' && targetStoryPath) {
        try {
          const fullStory = realpathSync(join(realRoot, targetStoryPath));
          if (fullStory === realRoot || fullStory.startsWith(realRoot + sep)) {
            storySource = initialReadFileSync(fullStory, 'utf8');
          }
        } catch {
          storySource = null;
        }
      }

      const bound = compiler.bindScenarioCriteriaText(rawText, {
        path: testPath,
        storyPath: targetStoryPath,
        storySource,
        space: 2,
      });
      if (bound.refusal) {
        errors.push({
          path: testPath,
          story_path: targetStoryPath,
          code: bound.refusal.code,
          section: bound.refusal.section,
          message: bound.refusal.message,
          ...(bound.refusal.hint ? { hint: bound.refusal.hint } : {}),
        });
        continue;
      }
      plannedWrites.push({
        path: testPath,
        fullPath: fullTestPath,
        story_path: targetStoryPath,
        changed: bound.changed,
        nextText: bound.text,
        bound_ids: bound.boundIds ?? [],
      });
    }
  }

  if (errors.length > 0) {
    if (jsonMode) {
      stdout.write(JSON.stringify({ ok: false, exit_code: 4, refusals: errors }, null, 2) + '\n');
    } else {
      for (const err of errors) {
        stderr.write(`${err.message}\n`);
        if (err.hint) stderr.write(`${err.hint}\n`);
      }
    }
    return 4;
  }

  for (const item of plannedWrites) {
    if (!item.changed) continue;
    fs.writeFileSync(item.fullPath, item.nextText, 'utf8');
  }

  if (jsonMode) {
    stdout.write(
      JSON.stringify(
        {
          ok: true,
          exit_code: 0,
          updated: plannedWrites.filter(r => r.changed).map(r => r.path),
          unchanged: plannedWrites.filter(r => !r.changed).map(r => r.path),
          files: plannedWrites.map(({ path, story_path, changed, bound_ids }) => ({
            path,
            story_path,
            changed,
            bound_ids,
          })),
        },
        null,
        2,
      ) + '\n',
    );
    return 0;
  }

  for (const item of plannedWrites) {
    if (item.changed) {
      stdout.write(
        `Bound ${item.bound_ids.length} criterion ID${item.bound_ids.length === 1 ? '' : 's'} in ${item.path} (${item.story_path}). Review with git diff.\n`,
      );
    } else {
      stdout.write(`${item.path}: criteria already bound to ${item.story_path}.\n`);
    }
  }
  return 0;
}

export function runtimePreflightSlice() {
  const mod = rawRuntimePreflightSlice();
  return {
    ...mod,
    NO_TESTS,
    captureSource,
    createStrictSourceAccess,
    expectedTestPath,
    fillHashes,
    findTests,
    hasAcceptance,
    isStoryPath,
    lintLocalHygiene: (input, ports = {}) => {
      const { isTestOwnedPath, resolveOwners } = hostFileOwner();
      const { lintRepoAntiPatterns } = req('./repo-hygiene-lint.mjs');
      const baseWarnings = mod.lintLocalHygiene(
        input,
        withPortDefaults(seamSelectionPorts(ports), { isTestOwnedPath, promptClaims: () => [], resolveOwners }),
      );
      return [
        ...new Set([
          ...baseWarnings,
          ...lintRepoAntiPatterns(input),
          ...lintShortScenarioFiles(input?.root, ports, {
            tests: input?.tests,
          }),
        ]),
      ];
    },
    matchTests,
    orphanSummary,
    preflight,
    prepareHashSelection: (input, ports = {}) => mod.prepareHashSelection(input, seamSelectionPorts(ports)),
    selectTests,
    sharedSourceFiles,
    storyCriteria,
    whyNoTests,
  };
}

export function runtimeOutcomeSlice() {
  const mod = rawRuntimeOutcomeSlice();
  return {
    ...mod,
    COMMAND_EXIT_CODE,
    STATE_EXIT_CODES,
    exitFor,
    outcomeExitCode,
  };
}

export function runtimeOutputSlice() {
  const mod = rawRuntimeOutputSlice();
  return {
    ...mod,
    PROMPT_TESTS_LABEL,
    PROMPT_TESTS_WORDS,
    exitCodeFor,
    outcomeExitCode,
    renderJson,
    renderText,
    storyLines,
    summaryLine,
  };
}

export function runtimeClientSlice() {
  const mod = rawRuntimeClientSlice();
  return {
    ...mod,
    acquireCaseWriteOwnership,
    applyPendingCase,
    applyPendingCaseWithHandoff,
    checkRuntimeHealth,
    createSavedStoryEvidenceReader,
    health,
    readContractHistory,
    reconcileCheckBatch,
    reconcileCheckReceipt,
    reconcileStaleReservations,
    runtimeOrigin,
    runtimeWorkspaceMigrationStore,
    resendableStoryChecks,
    saveDoorCase,
    saveDoorCaseResult,
    savedStoryEvidence,
  };
}

export function buildCheckPlan(input, ports = {}) {
  const { headerPrompts } = hostFileOwner();
  return runtimeBuildCheckPlan(input, withPortDefaults(seamSelectionPorts(ports), { headerPrompts }));
}

export function selectJourneys(tests, selector, ports = {}) {
  return rawSelectJourneys(tests, selector, seamSelectionPorts(ports));
}

export function composeProductTry(input, ports = {}) {
  const { parseProductDocuments, parseProductWorldWriters } = hostProductDocuments();
  const compiler = hostScenarioCompiler();
  let effectivePorts = withPortDefaults(seamSelectionPorts(ports), { parseProductDocuments, parseProductWorldWriters });
  if (
    input &&
    typeof input === 'object' &&
    typeof input.root === 'string' &&
    typeof input.testPath === 'string' &&
    input.testPath &&
    typeof effectivePorts.readFile === 'function'
  ) {
    const targetAbs = join(input.root, input.testPath);
    const baseRead = effectivePorts.readFile;
    const baseStat = effectivePorts.statFile;
    effectivePorts = {
      ...effectivePorts,
      readFile(fullPath, ...rest) {
        const raw = baseRead(fullPath, ...rest);
        if (fullPath !== targetAbs) return raw;
        const rawText = typeof raw === 'string' ? raw : Buffer.isBuffer(raw) ? raw.toString('utf8') : null;
        if (rawText === null) return raw;
        let parsed;
        try {
          parsed = compiler.parseExactScenarioJson(rawText);
        } catch {
          return raw;
        }
        if (!compiler.needsScenarioCompile(parsed)) return raw;
        let pairedStoryPath = typeof parsed.story_path === 'string' && parsed.story_path ? parsed.story_path : null;
        if (!pairedStoryPath) {
          const base = basename(input.testPath, '.json');
          const stems = [base];
          for (let at = base.lastIndexOf('.'); at > 0; at = base.lastIndexOf('.', at - 1)) {
            stems.push(base.slice(0, at));
          }
          for (const cand of stems.flatMap(stem => [`user_stories/journeys/${stem}.md`, `user_stories/${stem}.md`])) {
            try {
              if (typeof baseStat === 'function' && baseStat(join(input.root, cand), { presenceOnly: true })?.exists) {
                pairedStoryPath = cand;
                break;
              }
            } catch {}
          }
          if (!pairedStoryPath && typeof input.journey === 'string' && input.journey) {
            pairedStoryPath = `user_stories/journeys/${base}.md`;
          }
        }
        let storySource = null;
        if (pairedStoryPath) {
          try {
            if (typeof baseStat === 'function' && baseStat(join(input.root, pairedStoryPath), { presenceOnly: true })?.exists) {
              const sRaw = baseRead(join(input.root, pairedStoryPath));
              storySource = typeof sRaw === 'string' ? sRaw : Buffer.isBuffer(sRaw) ? sRaw.toString('utf8') : null;
            }
          } catch {
            storySource = null;
          }
        }
        const compiled = compiler.compileScenarioText(rawText, {
          path: input.testPath,
          storyPath: pairedStoryPath,
          storySource,
        });
        if (compiled.refusal || !compiled.changed) return raw;
        return Buffer.isBuffer(raw) ? Buffer.from(compiled.text, 'utf8') : compiled.text;
      },
    };
  }
  return runtimeComposeProductTry(input, effectivePorts);
}

export function readAgentScenarios(input, ports = {}) {
  return rawReadAgentScenarios(input, seamSelectionPorts(ports));
}

export function createTryGuide(options = {}) {
  const givenPorts = options.ports ?? {};
  return runtimeCreateTryGuide({
    ...options,
    ports: withPortDefaults(seamSelectionPorts(withEligibilityDefault(givenPorts, lazyEvidenceEligibility)), {
      redaction: seamRedaction(givenPorts),
    }),
  });
}

export function buildProjectCard(input = {}) {
  return runtimeBuildProjectCard(withEligibilityDefault(input, lazyEvidenceEligibility));
}

export function readContractHistory(input, ports = {}) {
  const cwd = input?.root ?? input?.cwd ?? process.cwd();
  return withScenarioOverlay(
    { cwd, ports, interceptFd: true },
    () => runtimeReadContractHistory(input, seamSelectionPorts(withEligibilityDefault(ports, lazyEvidenceEligibility))),
  );
}

export function runContracts(input, ports = {}) {
  runtimeClientSlice();
  const cwd = input?.cwd ?? process.cwd();
  return withScenarioOverlay(
    { cwd, ports, interceptFd: true },
    () => runtimeRunContracts(input, seamSelectionPorts(withEligibilityDefault(ports, lazyEvidenceEligibility))),
  );
}

export async function runJobs(input = {}, ports = {}) {
  const { NAMES } = await import('./shared/command-names.mjs');
  const commands = input?.client?.commands ?? [NAMES.test, NAMES.lint, NAMES.run];
  const client = { ...(input?.client ?? {}), commands };
  const baseEnv = input?.env ?? ports?.env ?? process.env;
  const statePrep = prepareRuntimeStateEnv({
    env: baseEnv,
    cwd: input?.cwd ?? process.cwd(),
    needsWrite: false,
    stderr: ports?.stderr ?? process.stderr,
    quiet: true,
  });
  const effectiveInput = statePrep.fellBack ? { ...input, env: statePrep.env, client } : { ...input, client };
  const effectivePorts = statePrep.fellBack ? { ...ports, env: statePrep.env } : ports;
  return runtimeRunJobs(effectiveInput, effectivePorts);
}

export async function checkRuntimeHealth(input, ports = {}) {
  await import('./secret-redaction.mjs');
  return runtimeCheckHealth(input, withPortDefaults(ports, { redaction: seamRedaction(ports) }));
}

export async function loadRuntimeClient() {
  const [{ DEFAULT_RUNTIME_URL: defaultUrl, checkRuntimeHealth: rawCheckHealth, runtimeOrigin: rawOrigin }] =
    await Promise.all([runtimeLoadClient(), import('./secret-redaction.mjs')]);
  const boundHealth = (input, ports = {}) =>
    rawCheckHealth(input, withPortDefaults(ports, { redaction: seamRedaction(ports) }));
  return {
    DEFAULT_RUNTIME_URL: defaultUrl,
    runtimeOrigin: rawOrigin,
    checkRuntimeHealth: boundHealth,
    health: boundHealth,
  };
}

const NON_EXEC_CHECK_FLAGS = [
  '--lint', '--local', '--files', '--explain-bindings',
  '--read', '--retry', '--retry-unresolved', '--reconcile', '--reconcile-stale', '--request', '--screen', '--drawing', '--look', '--emit-v1', '--write', '--bind-criteria',
];
const FRESH_INCOMPATIBLE_CHECK_FLAGS = [
  '--read', '--retry', '--reconcile', '--reconcile-stale', '--files', '--explain-bindings',
  '--request', '--lint', '--local', '--screen', '--drawing', '--look',
  '--emit-v1', '--write', '--bind-criteria',
];
const AFFECTED_ALLOWED_EXEC_FLAGS = new Set([
  '--affected', '--json', '--details', '--timeout', '--batch-timeout',
  '--max-calls', '--max-total-calls', '--no-restart-replacement', '--cache-clear', '--fresh',
]);
const UUID_RE = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const BATCH_RE = /^\d{8}-\d{6}-[a-z0-9]{4}$/;

function isPlainObject(value) {
  return value !== null && typeof value === 'object' && !Array.isArray(value);
}

function wrapFetchForFresh(baseFetch, matchPathname) {
  if (typeof baseFetch !== 'function') return baseFetch;
  const wrapped = async (url, init) => {
    const method = String(init?.method ?? 'GET').toUpperCase();
    let pathname = '';
    try {
      pathname = new URL(String(url), 'http://localhost').pathname;
    } catch {
      return baseFetch(url, init);
    }
    if (method !== 'POST' || !matchPathname(pathname)) return baseFetch(url, init);
    if (init?.body instanceof FormData) {
      const reqPart = init.body.get('request');
      if (reqPart && typeof reqPart.text === 'function') {
        try {
          const parsed = JSON.parse(await reqPart.text());
          if (isPlainObject(parsed) && parsed.fresh !== true) {
            const nextForm = new FormData();
            for (const [key, value] of init.body.entries()) {
              if (key === 'request') {
                nextForm.set(
                  'request',
                  new Blob([JSON.stringify({ ...parsed, fresh: true })], { type: 'application/json' }),
                  'request.json',
                );
              } else if (typeof File !== 'undefined' && value instanceof File) {
                nextForm.append(key, value, value.name);
              } else {
                nextForm.append(key, value);
              }
            }
            return baseFetch(url, { ...init, body: nextForm });
          }
        } catch {
          /* Preserve original body on malformed payload. */
        }
      }
      return baseFetch(url, init);
    }
    if (typeof init?.body === 'string') {
      try {
        const parsed = JSON.parse(init.body);
        if (isPlainObject(parsed) && parsed.fresh === undefined) {
          return baseFetch(url, { ...init, body: JSON.stringify({ ...parsed, fresh: true }) });
        }
      } catch {
        /* Preserve original body on malformed payload. */
      }
    }
    return baseFetch(url, init);
  };
  if (baseFetch.__pddLegacyCriteriaWrapped) {
    Object.defineProperty(wrapped, '__pddLegacyCriteriaWrapped', { value: true });
  }
  return wrapped;
}

function isSafeRegularJsonFile(filePath, maxBytes = 4 * 1024 * 1024) {
  if (typeof filePath !== 'string' || !filePath) return false;
  try {
    const stat = fs.lstatSync(filePath);
    return !stat.isSymbolicLink() && stat.isFile() && stat.nlink === 1 && stat.size <= maxBytes;
  } catch {
    return false;
  }
}

function safeRequestIdDisplay(value) {
  if (typeof value === 'string') return value;
  if (value === undefined || value === null) return '';
  try {
    return String(value);
  } catch {
    return `[${typeof value}]`;
  }
}

function findExistingTryForFresh(cwd, words, rawOptions = {}, env = process.env, ports = {}) {
  try {
    const root = repoTopRoot(cwd);
    if (!root) return null;
    const realRoot = realpathSync(root);
    const home = env?.HOME || process.env.HOME || homedir();
    const stateRoot = resolve(env?.PDD_STATE_DIR || join(home, '.pdd', 'runtime'));
    const repoKey = createHash('sha256').update(realRoot).digest('hex').slice(0, 16);
    const repoStatePath = join(stateRoot, 'repos', `${repoKey}.json`);
    if (!isSafeRegularJsonFile(repoStatePath, 4 * 1024 * 1024)) return null;
    const repoState = JSON.parse(initialReadFileSync(repoStatePath, 'utf8'));
    const tries = repoState?.tries;
    if (!isPlainObject(tries) || Object.keys(tries).length === 0) return null;
    const found = findTests({ root: realRoot }, ports);
    if (rawOptions?.['--product'] === true) {
      const journey = rawOptions['--journey'];
      let target = null;
      if (journey === undefined && words.length === 1) {
        const normalized = normalizeSelectionWords(words, cwd, realRoot, found);
        const selection = selectTests(found, normalized);
        if (selection?.selected?.length === 1) target = selection.selected[0];
      } else {
        let journeyPaths = [];
        try {
          journeyPaths = selectJourneys(
            (found.tests ?? []).map(test => ({ testPath: test.path, storyPath: test.storyPath })),
            journey,
            ports,
          );
        } catch {
          journeyPaths = [];
        }
        if (!journeyPaths.length && journey === undefined) {
          if (found.tests?.length === 1) {
            target = found.tests[0];
          }
        } else {
          const requested =
            words.length > 0
              ? new Set(selectTests(found, normalizeSelectionWords(words, cwd, realRoot, found))?.selected?.map(t => t.path) ?? [])
              : null;
          const matched = (found.tests ?? []).filter(
            test => journeyPaths.includes(test.path) && (!requested || requested.has(test.path)),
          );
          if (matched.length === 1) target = matched[0];
        }
      }
      if (target) {
        return isPlainObject(tries[target.path])
          ? { story: words.length === 1 ? words[0] : null, product: true, title: target.title || target.story || 'this product' }
          : null;
      }
      if (journey === undefined && words.length === 0) {
        const productEntries = Object.entries(tries).filter(([, value]) => isPlainObject(value?.product_setup));
        if (productEntries.length === 1) {
          return { story: null, product: true, title: 'this product' };
        }
      }
      return null;
    }
    if (words.length === 1) {
      const normalized = normalizeSelectionWords(words, cwd, realRoot, found);
      const selection = selectTests(found, normalized);
      const target = selection?.selected?.length === 1 ? selection.selected[0] : null;
      if (!target) return null;
      const existing = tries[target.path];
      if (!isPlainObject(existing)) return null;
      return { story: target.story, title: target.title || target.story };
    }
    if (words.length === 0) {
      const wholeEntry = Object.entries(tries).find(([, value]) => isPlainObject(value?.simulation_scope));
      if (wholeEntry) return { story: null, title: 'this project' };
      const sorted = [...(found.tests ?? [])].sort((a, b) => a.path.localeCompare(b.path));
      const first = sorted[0];
      if (first && isPlainObject(tries[first.path])) {
        return { story: first.story, title: first.title || first.story };
      }
    }
  } catch {
    /* Let runtimeRunTry report selection or repository errors. */
  }
  return null;
}

async function runCheckReconcileCommand(input = {}, ports = {}) {
  const stdout = ports.stdout ?? process.stdout;
  const stderr = ports.stderr ?? process.stderr;
  const rawOptions = input?.options ?? {};
  const words = commandWords(input);
  if (words.length > 0 || Object.keys(rawOptions).some(key => !['--reconcile', '--json'].includes(key))) {
    stderr.write('Use pdd test --reconcile REQUEST_ID|BATCH [--json] without other options or Stories.\n');
    return 2;
  }
  const rawTarget = rawOptions['--reconcile'];
  const target = typeof rawTarget === 'string' ? rawTarget.trim() : '';
  const isUuid = typeof rawTarget === 'string' && UUID_RE.test(target);
  const isBatch = typeof rawTarget === 'string' && BATCH_RE.test(target);
  if (!isUuid && !isBatch) {
    stderr.write(`Invalid --reconcile target "${cleanText(safeRequestIdDisplay(rawTarget))}". Pass a CHECK request UUID or a local batch ID (e.g. 20261107-182617-8r61).\n`);
    return 2;
  }
  if (isBatch) {
    try {
      const result = await reconcileCheckBatch(
        { cwd: input?.cwd ?? process.cwd(), batchId: target },
        ports,
      );
      if (rawOptions['--json'] === true) {
        stdout.write(`${JSON.stringify(result)}\n`);
      } else {
        const { formatBatchReconciliation } = await import('./core/reconcile-format.mjs');
        stdout.write(`${formatBatchReconciliation(result)}\n`);
      }
      return result?.remaining_unresolved_count === 0 ? 0 : 3;
    } catch (error) {
      if (error?.code === 'invalid-batch-id' || error?.exitCode === 2) {
        stderr.write(`${causeText(error.message) || 'Invalid local batch ID.'}\n`);
        return 2;
      }
      if (error?.exitCode === 5) {
        stderr.write(`${causeText(error.message) || 'Batch reconciliation is unavailable.'}\n`);
        return 5;
      }
      const detail = causeText(error?.message ?? error);
      stderr.write(`Batch reservation reconciliation failed.${detail ? ` Reason: ${detail}` : ''}\n`);
      return 3;
    }
  }
  try {
    const result = await reconcileCheckReceipt(
      { cwd: input?.cwd ?? process.cwd(), requestId: target },
      ports,
    );
    if (rawOptions['--json'] === true) {
      stdout.write(`${JSON.stringify(result)}\n`);
    } else {
      const { formatCheckReconciliation } = await import('./core/reconcile-format.mjs');
      stdout.write(`${formatCheckReconciliation(result)}\n`);
    }
    return result?.available === true ? 0 : 3;
  } catch (error) {
    if (error?.code === 'invalid-request-id' || error?.exitCode === 2) {
      stderr.write(`${causeText(error.message) || 'Invalid CHECK request UUID.'}\n`);
      return 2;
    }
    if (error?.code === 'reconciliation-unsupported' || error?.exitCode === 5) {
      stderr.write(`${causeText(error.message) || 'CHECK receipt reconciliation is unavailable.'}\n`);
      return 5;
    }
    const detail = causeText(error?.message ?? error);
    stderr.write(`CHECK receipt reconciliation failed.${detail ? ` Reason: ${detail}` : ''}\n`);
    return 3;
  }
}

async function runCheckReconcileStaleCommand(input = {}, ports = {}) {
  const stdout = ports.stdout ?? process.stdout;
  const stderr = ports.stderr ?? process.stderr;
  const rawOptions = input?.options ?? {};
  const words = commandWords(input);
  if (rawOptions['--reconcile-stale'] !== true) {
    stderr.write('--reconcile-stale takes no value.\n');
    return 2;
  }
  if (words.length > 0 || Object.keys(rawOptions).some(key => !['--reconcile-stale', '--json'].includes(key))) {
    stderr.write('Use pdd test --reconcile-stale [--json] without other options or Stories.\n');
    return 2;
  }
  try {
    const result = await reconcileStaleReservations(
      { cwd: input?.cwd ?? process.cwd() },
      ports,
    );
    if (rawOptions['--json'] === true) {
      stdout.write(`${JSON.stringify(result)}\n`);
    } else {
      const { formatStaleReconciliation } = await import('./core/reconcile-format.mjs');
      stdout.write(`${formatStaleReconciliation(result)}\n`);
    }
    return result?.remaining_unresolved_count === 0 ? 0 : 3;
  } catch (error) {
    if (error?.exitCode === 2) {
      stderr.write(`${causeText(error.message) || 'Invalid --reconcile-stale request.'}\n`);
      return 2;
    }
    if (error?.exitCode === 5) {
      stderr.write(`${causeText(error.message) || 'Stale reservation reconciliation is unavailable.'}\n`);
      return 5;
    }
    const detail = causeText(error?.message ?? error);
    stderr.write(`Stale reservation reconciliation failed.${detail ? ` Reason: ${detail}` : ''}\n`);
    return 3;
  }
}

function realishPath(targetPath) {
  const parts = [];
  let current = resolve(targetPath);
  for (;;) {
    try {
      return join(realpathSync(current), ...parts.reverse());
    } catch {
      parts.push(current.slice(dirname(current).length + 1));
      const parent = dirname(current);
      if (parent === current) return resolve(targetPath);
      current = parent;
    }
  }
}

function isPathInside(child, parent) {
  const rel = relative(parent, child);
  return rel === '' || (!rel.startsWith('..') && !rel.startsWith(sep) && rel !== '..');
}

function readRepoLastBatch(stateDir, root) {
  if (!stateDir || !root) return null;
  let realRoot;
  try {
    realRoot = realpathSync(root);
  } catch {
    return null;
  }
  const key = createHash('sha256').update(realRoot).digest('hex').slice(0, 16);
  const repoPath = join(stateDir, 'repos', `${key}.json`);
  if (!isSafeRegularJsonFile(repoPath, 4 * 1024 * 1024)) return null;
  try {
    const record = JSON.parse(initialReadFileSync(repoPath, 'utf8'));
    if (!isPlainObject(record) || typeof record.last_batch !== 'string' || !BATCH_RE.test(record.last_batch)) {
      return null;
    }
    return record.last_batch;
  } catch {
    return null;
  }
}

function hasSavedSummaryError(stateDir, batchId) {
  if (!stateDir || typeof batchId !== 'string' || !BATCH_RE.test(batchId)) return false;
  const sumPath = join(stateDir, 'batches', batchId, 'summary.json');
  if (!isSafeRegularJsonFile(sumPath, 16 * 1024 * 1024)) return false;
  try {
    const savedSummary = JSON.parse(initialReadFileSync(sumPath, 'utf8'));
    return isPlainObject(savedSummary) && typeof savedSummary.message === 'string';
  } catch {
    return false;
  }
}

// #3738: prompt clauses no step cited in a saved batch, or null (wrong repo, no clause table, or no complete citations).
async function uncitedClausesForBatch(stateDir, batchId, root) {
  if (!stateDir || !root || typeof batchId !== 'string' || !BATCH_RE.test(batchId)) return null;
  const folder = join(stateDir, 'batches', batchId);
  try {
    const folderStat = initialLstatSync(folder);
    if (folderStat.isSymbolicLink() || !folderStat.isDirectory()) return null;
  } catch {
    return null;
  }
  const batchPath = join(folder, 'batch.json');
  if (!isSafeRegularJsonFile(batchPath, 16 * 1024 * 1024)) return null;
  try {
    const batch = JSON.parse(initialReadFileSync(batchPath, 'utf8'));
    if (
      !isPlainObject(batch) ||
      typeof batch.root !== 'string' ||
      realishPath(batch.root) !== realishPath(root) ||
      (batch.intent !== 'check' && !(batch.version === 1 && batch.intent === undefined))
    ) {
      return null;
    }
    const { uncitedClauses } = await import('./core/uncited-clauses.mjs');
    return uncitedClauses(batch, id => {
      if (!UUID_RE.test(id)) return null;
      const answerPath = join(folder, `${id}.json`);
      if (!isSafeRegularJsonFile(answerPath, 16 * 1024 * 1024)) return null;
      try {
        const answer = JSON.parse(initialReadFileSync(answerPath, 'utf8'));
        return answer?.requestId === id ? answer : null;
      } catch {
        return null;
      }
    });
  } catch {
    return null;
  }
}

function resolveRuntimeStateDir(env, root) {
  const dir = resolve(env?.PDD_STATE_DIR || join(env?.HOME || homedir(), '.pdd', 'runtime'));
  if (root && isPathInside(realishPath(dir), realishPath(root))) {
    return {
      dir: null,
      error: 'PDD_STATE_DIR is inside this repository. pdd keeps run state outside the repo. Choose another folder.',
    };
  }
  return { dir, error: null };
}

function priorReservationTtlMs(env) {
  const raw = env?.PDD_PRIOR_RESERVATION_TTL_HOURS;
  if (raw !== undefined && raw !== null && String(raw).trim() !== '') {
    const hours = Number(raw);
    if (Number.isFinite(hours) && hours > 0) return hours * 3_600_000;
  }
  return 24 * 3_600_000;
}

function parseBatchTimestampMs(batchId) {
  const m = /^(\d{4})(\d{2})(\d{2})-(\d{2})(\d{2})(\d{2})-[a-z0-9]{4}$/.exec(String(batchId ?? ''));
  if (!m) return null;
  const ts = Date.UTC(
    Number(m[1]),
    Number(m[2]) - 1,
    Number(m[3]),
    Number(m[4]),
    Number(m[5]),
    Number(m[6]),
  );
  return Number.isFinite(ts) ? ts : null;
}

function rowTimestampMs(batchId, saved, row) {
  if (Number.isFinite(row?.ended_at)) return row.ended_at;
  if (Number.isFinite(row?.sent_at)) return row.sent_at;
  const created = Date.parse(saved?.created_at ?? '');
  if (Number.isFinite(created)) return created;
  return parseBatchTimestampMs(batchId);
}

const LOCALLY_SETTLED_STATES = new Set(['passed', 'failed', 'refused', 'not_run']);

function isLocallySettledFromReceipts(folder, ids) {
  if (!Array.isArray(ids) || !ids.length) return false;
  for (const id of ids) {
    if (typeof id !== 'string' || !UUID_RE.test(id)) return false;
    const receiptPath = join(folder, `${id}.json`);
    if (!isSafeRegularJsonFile(receiptPath, 8 * 1024 * 1024)) return false;
    let receipt;
    try {
      receipt = JSON.parse(initialReadFileSync(receiptPath, 'utf8'));
    } catch {
      return false;
    }
    const matchedId = receipt?.requestId === id || receipt?.id === id;
    if (!isPlainObject(receipt) || receipt.command !== 'check' || !matchedId) return false;
    if (!LOCALLY_SETTLED_STATES.has(receipt.state)) return false;
    const refusalCode = receipt.result?.refusals?.[0]?.code ?? receipt.result?.report?.refusal?.code ?? null;
    if (refusalCode === 'capacity-full' || refusalCode === 'server-busy') return false;
    const calls = receipt.usage?.calls;
    if (!Number.isSafeInteger(calls) || calls < 0) return false;
  }
  return true;
}

function scanRepoStaleReservations(root, env, { now = Date.now(), excludeBatch = null } = {}) {
  const state = resolveRuntimeStateDir(env, root);
  if (state.error || !state.dir) return [];
  const batchesDir = join(state.dir, 'batches');
  let names;
  try {
    names = fs.readdirSync(batchesDir);
  } catch {
    return [];
  }
  const wantedRoot = realishPath(root);
  const ttlMs = priorReservationTtlMs(env);
  const staleBatches = [];
  for (const name of names.filter(item => typeof item === 'string' && BATCH_RE.test(item) && item !== excludeBatch).sort()) {
    const folder = join(batchesDir, name);
    try {
      const st = initialLstatSync(folder);
      if (st.isSymbolicLink() || !st.isDirectory()) continue;
    } catch {
      continue;
    }
    const batchPath = join(folder, 'batch.json');
    if (!isSafeRegularJsonFile(batchPath, 16 * 1024 * 1024)) continue;
    let saved;
    try {
      saved = JSON.parse(initialReadFileSync(batchPath, 'utf8'));
    } catch {
      continue;
    }
    if (
      !isPlainObject(saved) ||
      saved.intent !== 'check' ||
      typeof saved.root !== 'string' ||
      realishPath(saved.root) !== wantedRoot ||
      !Array.isArray(saved.rows)
    ) {
      continue;
    }
    let expiredCount = 0;
    let withinTtlCount = 0;
    for (const row of saved.rows) {
      if (!isPlainObject(row) || row.reservation_reconciled?.cleared === true) continue;
      const ids = Array.isArray(row.request_ids)
        ? row.request_ids.filter(id => typeof id === 'string' && id.length > 0)
        : [];
      if (!ids.length) continue;
      const stateVal = row.recovery_state ?? row.state;
      const needsCheck =
        ['sending', 'queued', 'running', 'unknown'].includes(stateVal) ||
        row.calls === 'unknown' ||
        row.accounting_complete === false;
      if (!needsCheck) continue;
      if (isLocallySettledFromReceipts(folder, ids)) continue;
      const ts = rowTimestampMs(name, saved, row);
      const pastTtl = ts !== null && Number.isFinite(now) && Number.isFinite(ttlMs) && now - ts >= ttlMs;
      if (pastTtl) expiredCount += 1;
      else withinTtlCount += 1;
    }
    if (expiredCount + withinTtlCount > 0) {
      staleBatches.push({ batch_id: name, expired_count: expiredCount, within_ttl_count: withinTtlCount });
    }
  }
  return staleBatches;
}

async function runWithBoundedTimeout(work, timeoutMs, parentSignal) {
  const controller = new AbortController();
  const onParentAbort = () => controller.abort(parentSignal?.reason ?? new Error('aborted'));
  if (parentSignal) {
    if (parentSignal.aborted) onParentAbort();
    else parentSignal.addEventListener('abort', onParentAbort, { once: true });
  }
  let timer = null;
  const timeoutPromise = new Promise((_, reject) => {
    timer = setTimeout(() => {
      const err = Object.assign(new Error(`timed out after ${timeoutMs}ms`), { code: 'auto-reconcile-timeout' });
      controller.abort(err);
      reject(err);
    }, timeoutMs);
    timer.unref?.();
  });
  const workPromise = Promise.resolve().then(() => work(controller.signal));
  workPromise.catch(() => {});
  try {
    return await Promise.race([workPromise, timeoutPromise]);
  } finally {
    if (timer !== null) clearTimeout(timer);
    if (parentSignal) parentSignal.removeEventListener('abort', onParentAbort);
  }
}

async function autoReconcileStaleIfNeeded({ cwd, options, ports, ergonomicsMod, excludeBatch = null }) {
  if (ports?.__skipAutoReconcile === true) return null;
  const env = ports?.env ?? process.env;
  const stderr = ports?.stderr ?? process.stderr;
  const quickCheck = ergonomicsMod.planAutoReconcile({ options, stale_batches: [] });
  if (quickCheck.reason === 'non-dispatch-mode') return null;
  const root = repoTopRoot(cwd);
  if (!root) return null;
  const now = typeof ports?.now === 'function' ? ports.now() : Date.now();
  const staleBatches = scanRepoStaleReservations(root, env, { now, excludeBatch });
  const envTimeout =
    env?.PDD_AUTO_RECONCILE_TIMEOUT_MS !== undefined && String(env.PDD_AUTO_RECONCILE_TIMEOUT_MS).trim() !== ''
      ? Number(env.PDD_AUTO_RECONCILE_TIMEOUT_MS)
      : null;
  const configuredTimeout =
    ports?.autoReconcileTimeoutMs !== undefined ? Number(ports.autoReconcileTimeoutMs) : envTimeout;
  const plan = ergonomicsMod.planAutoReconcile({
    options,
    stale_batches: staleBatches,
    configured_timeout_ms: configuredTimeout,
  });
  if (!plan.should_reconcile) return null;
  try {
    const result = await runWithBoundedTimeout(
      signal => reconcileStaleReservations({ cwd }, { ...ports, signal }),
      plan.timeout_ms,
      ports?.signal,
    );
    if (result?.cleared_count > 0) {
      stderr.write(
        `Auto-reconciled ${result.cleared_count} stale prior reservation${result.cleared_count === 1 ? '' : 's'} across ${result.batches_inspected} batch${result.batches_inspected === 1 ? '' : 'es'} (${result.remaining_unresolved_count} remaining).\n`,
      );
    }
    return result;
  } catch (error) {
    const detail = causeText(error?.message ?? error) || 'unavailable';
    stderr.write(`Warning: auto-reconciliation of stale prior reservations skipped (${detail}); continuing check run.\n`);
    return { skipped: true, error: detail };
  }
}

function captureStreamSink() {
  return {
    text: '',
    write(chunk, ...rest) {
      this.text +=
        typeof chunk === 'string'
          ? chunk
          : Buffer.isBuffer(chunk) || chunk instanceof Uint8Array
            ? Buffer.from(chunk).toString('utf8')
            : String(chunk);
      const cb = rest.find(arg => typeof arg === 'function');
      if (cb) cb();
      return true;
    },
  };
}

async function runAffectedFilesDryRun(input = {}, ports = {}) {
  const cwd = input?.cwd ?? process.cwd();
  const stdout = ports.stdout ?? process.stdout;
  const stderr = ports.stderr ?? process.stderr;
  const env = ports.env ?? process.env;
  const rawOptions = input?.options ?? {};
  const isJson = rawOptions['--json'] === true;
  const appMap = rawOptions['--app-map'];

  const root = repoTopRoot(cwd);
  if (!root) {
    stderr.write('pdd test works in a Git repository. Run it inside your project.\n');
    return 2;
  }

  const [, { headerPrompts }] = await Promise.all([
    import('./secret-redaction.mjs'),
    import('./file-owner.mjs'),
  ]);

  const lazyOverlay = { cwd, ports, map: undefined };
  return withScenarioOverlay(lazyOverlay, async () => {
    let found;
    try {
      found = findTests({ root, excludeFixtureProjects: true }, ports);
    } catch (error) {
      stderr.write(`${causeText(error?.message ?? error) || 'Could not discover repository tests.'}\n`);
      return typeof error?.exitCode === 'number' ? error.exitCode : 2;
    }
    if (!found?.tests?.length) {
      const lines = [
        NO_TESTS,
        ...whyNoTests(root, found?.discoveryVisible ?? found?.visible ?? [], found, ports),
        ...(found?.excludedFixtureProjects ?? []).map(p => `Warning: skipped nested fixture project ${p}.`),
      ];
      stderr.write(`${lines.join('\n')}\n`);
      return 2;
    }

    const rawBase =
      input?.workflow !== undefined
        ? input.workflow?.base_sha
        : ports.workflowBaseSha !== undefined && ports.workflowBaseSha !== null
          ? typeof ports.workflowBaseSha === 'function'
            ? ports.workflowBaseSha({ root, env })
            : ports.workflowBaseSha
          : resolveWorkflowBaseSha({ root, env, allRunsPort: ports.allRuns ?? lazyAllRuns });
    const base = /^[a-f0-9]{40}$/.test(rawBase ?? '') ? rawBase : 'HEAD';

    const planningPorts = {
      headerPrompts: ports.headerPrompts ?? headerPrompts,
      capture: ports.captureSource ?? captureSource,
      isStoryPath,
      hasAcceptance,
      matchTests,
      orphanSummary,
      ...ports.checkPlanPorts,
    };

    const checkPlan = buildCheckPlan(
      {
        root,
        found,
        selected: found.tests,
        rows: [],
        full: true,
        base,
        affected: true,
        allowMissingInterfaces: true,
      },
      planningPorts,
    );
    const checkSelection = selectCheckTests(checkPlan, { affected: true });
    const affectedTests = checkSelection.tests;
    const affectedStories = checkPlan.stories.filter(s => s.role === 'target').map(s => s.story_path);
    const omittedStories = checkPlan.stories.filter(s => s.role !== 'target').map(s => s.story_path);

    let resolvedAppMap = appMap;
    if (typeof appMap === 'string' && appMap.length > 0) {
      try {
        const realCwd = realpathSync(cwd);
        const realRoot = realpathSync(root);
        const relAppMap = relative(realRoot, resolve(realCwd, appMap)).split(sep).join('/');
        if (relAppMap && relAppMap !== '..' && !relAppMap.startsWith('../') && found.visible?.has(relAppMap)) {
          resolvedAppMap = relAppMap;
        }
      } catch {}
    }

    const filesOptions = {
      '--files': true,
      ...(isJson ? { '--json': true } : {}),
      ...(resolvedAppMap !== undefined ? { '--app-map': resolvedAppMap } : {}),
    };
    const capturedOut = captureStreamSink();
    const capturedErr = captureStreamSink();
    const filesPorts = seamRuntimePorts(
      withPortDefaults(withEligibilityDefault(ports, lazyEvidenceEligibility), {
        headerPrompts,
        redaction: seamRedaction(ports),
      }),
      { cwd: root },
    );
    filesPorts.stdout = capturedOut;
    filesPorts.stderr = capturedErr;

    const exitCode = await runtimeRunCheck(
      {
        ...input,
        cwd: root,
        words: affectedTests,
        options: filesOptions,
        cache: false,
      },
      filesPorts,
    );

    if (isJson) {
      let parsed = null;
      try {
        parsed = capturedOut.text.trim() ? JSON.parse(capturedOut.text) : null;
      } catch {
        parsed = null;
      }
      if (isPlainObject(parsed)) {
        const augmented = {
          ...parsed,
          affected: true,
          ai_calls: 0,
          check_selection: checkSelection,
          check_plan: checkPlan,
          affected_stories: affectedStories,
          omitted_stories: omittedStories,
        };
        stdout.write(`${JSON.stringify(augmented)}\n`);
      } else if (capturedOut.text) {
        stdout.write(capturedOut.text);
      }
      if (capturedErr.text) stderr.write(capturedErr.text);
      return exitCode;
    }

    const totalTests = found.tests.length;
    const baselineCount = checkSelection.baseline_tests.length;
    stdout.write(
      `Affected selection: ${affectedTests.length} of ${totalTests} test${totalTests === 1 ? '' : 's'} (${affectedStories.length} ${affectedStories.length === 1 ? 'Story' : 'Stories'}) selected; ${baselineCount} omitted baseline test${baselineCount === 1 ? '' : 's'}. 0 AI calls.\n`,
    );
    for (const story of checkPlan.stories.filter(s => s.role === 'target')) {
      stdout.write(`  target: ${story.story_path} (${story.tests.join(', ')}) — ${story.reason}\n`);
    }
    if (capturedOut.text) stdout.write(capturedOut.text);
    if (capturedErr.text) stderr.write(capturedErr.text);
    return exitCode;
  });
}

function readBatchLocalReceiptsAndSummary(batchDir, rows) {
  const receiptsById = {};
  for (const row of rows) {
    const ids = Array.isArray(row?.request_ids)
      ? row.request_ids.filter(id => typeof id === 'string' && UUID_RE.test(id))
      : [];
    const lastId = ids.length > 0 ? ids[ids.length - 1] : null;
    if (!lastId) continue;
    const receiptPath = join(batchDir, `${lastId}.json`);
    if (!isSafeRegularJsonFile(receiptPath, 8 * 1024 * 1024)) continue;
    try {
      const receipt = JSON.parse(initialReadFileSync(receiptPath, 'utf8'));
      const matchedId = receipt?.requestId === lastId || receipt?.id === lastId || receipt?.request_id === lastId;
      if (isPlainObject(receipt) && receipt.command === 'check' && matchedId && typeof receipt.state === 'string') {
        receiptsById[lastId] = receipt.state;
      }
    } catch {
      /* Ignore unreadable local receipt; keep batch row state. */
    }
  }
  const summaryByTest = new Map();
  const summaryPath = join(batchDir, 'summary.json');
  if (isSafeRegularJsonFile(summaryPath, 16 * 1024 * 1024)) {
    try {
      const summary = JSON.parse(initialReadFileSync(summaryPath, 'utf8'));
      if (Array.isArray(summary?.rows)) {
        for (const sRow of summary.rows) {
          if (isPlainObject(sRow) && typeof sRow.test === 'string') {
            summaryByTest.set(sRow.test, sRow);
          }
        }
      }
    } catch {
      /* Ignore malformed summary.json; batch.json remains primary. */
    }
  }
  return { receiptsById, summaryByTest };
}

async function runRetryUnresolvedCommand(input = {}, ergoPlan, ports = {}, ergonomicsMod) {
  const batchId = ergoPlan.batch_id;
  const cwd = input?.cwd ?? process.cwd();
  const env = ports.env ?? process.env;
  const stdout = ports.stdout ?? process.stdout;
  const stderr = ports.stderr ?? process.stderr;
  const isJson = ergoPlan.forwarded_options['--json'] === true;

  const root = repoTopRoot(cwd);
  if (!root) {
    stderr.write('pdd test works in a Git repository. Run it inside your project.\n');
    return 2;
  }

  const state = resolveRuntimeStateDir(env, root);
  if (state.error) {
    stderr.write(`${state.error}\n`);
    return 2;
  }

  const batchDir = join(state.dir, 'batches', batchId);
  const batchPath = join(batchDir, 'batch.json');
  try {
    const st = initialLstatSync(batchDir);
    if (st.isSymbolicLink() || !st.isDirectory()) {
      stderr.write(`No saved batch ${batchId}.\n`);
      return 2;
    }
  } catch {
    stderr.write(`No saved batch ${batchId}.\n`);
    return 2;
  }
  if (!isSafeRegularJsonFile(batchPath, 16 * 1024 * 1024)) {
    stderr.write(`No saved batch ${batchId}.\n`);
    return 2;
  }

  let saved;
  try {
    saved = JSON.parse(initialReadFileSync(batchPath, 'utf8'));
  } catch {
    stderr.write(`Saved batch ${batchId} is unreadable or invalid.\n`);
    return 2;
  }
  if (!isPlainObject(saved) || !Array.isArray(saved.rows)) {
    stderr.write(`Saved batch ${batchId} is unreadable or invalid.\n`);
    return 2;
  }
  if (typeof saved.root !== 'string' || realishPath(saved.root) !== realishPath(root)) {
    stderr.write('This saved batch belongs to a different repository.\n');
    return 2;
  }
  if (saved.intent !== 'check' && !(saved.version === 1 && saved.intent === undefined)) {
    stderr.write('The saved batch has no Check intent. Start a fresh selected pdd test.\n');
    return 2;
  }

  // Reconcile expired / unresolved reservations on the target batch first (bounded, fail-open).
  const envTimeout =
    env?.PDD_AUTO_RECONCILE_TIMEOUT_MS !== undefined && String(env.PDD_AUTO_RECONCILE_TIMEOUT_MS).trim() !== ''
      ? Number(env.PDD_AUTO_RECONCILE_TIMEOUT_MS)
      : null;
  const configuredTimeout =
    ports?.autoReconcileTimeoutMs !== undefined ? Number(ports.autoReconcileTimeoutMs) : envTimeout;
  const timeoutPlan = ergonomicsMod.planAutoReconcile({
    options: {},
    stale_batches: [{ batch_id: batchId, expired_count: 1, within_ttl_count: 0 }],
    configured_timeout_ms: configuredTimeout,
  });

  let reconcileResult = null;
  try {
    reconcileResult = await runWithBoundedTimeout(
      signal => reconcileCheckBatch({ cwd, batchId }, { ...ports, signal }),
      timeoutPlan.timeout_ms,
      ports?.signal,
    );
    if (reconcileResult?.cleared_count > 0) {
      stderr.write(
        `Reconciled batch ${batchId}: ${reconcileResult.cleared_count} reservation${reconcileResult.cleared_count === 1 ? '' : 's'} cleared (${reconcileResult.remaining_unresolved_count} remaining).\n`,
      );
    }
  } catch (error) {
    const detail = causeText(error?.message ?? error) || 'unavailable';
    stderr.write(`Warning: reconciliation for batch ${batchId} skipped (${detail}); continuing retry.\n`);
    reconcileResult = { batch: batchId, skipped: true, error: detail };
  }

  // Re-read batch.json after reconciliation so newly settled passing rows are not needlessly re-run.
  if (isSafeRegularJsonFile(batchPath, 16 * 1024 * 1024)) {
    try {
      const refreshed = JSON.parse(initialReadFileSync(batchPath, 'utf8'));
      if (isPlainObject(refreshed) && Array.isArray(refreshed.rows)) saved = refreshed;
    } catch {
      /* Retain already-parsed saved batch. */
    }
  }

  const { receiptsById, summaryByTest } = readBatchLocalReceiptsAndSummary(batchDir, saved.rows);
  const normalizedRows = saved.rows.map(row => {
    if (!isPlainObject(row)) return row;
    const sRow = typeof row.test === 'string' ? summaryByTest.get(row.test) : null;
    const noteCode =
      (isPlainObject(row.note) && typeof row.note.code === 'string' ? row.note.code : null) ??
      (isPlainObject(sRow?.reason) && typeof sRow.reason.code === 'string' ? sRow.reason.code : null);
    const failedCount = Math.max(
      Array.isArray(row.failed_checks) ? row.failed_checks.length : 0,
      Array.isArray(sRow?.failed_checks) ? sRow.failed_checks.length : 0,
    );
    const refusalCount = Math.max(
      Array.isArray(row.refusals) ? row.refusals.length : 0,
      Array.isArray(sRow?.refusals) ? sRow.refusals.length : 0,
    );
    return {
      test: row.test,
      state: row.state ?? sRow?.state ?? '',
      recovery_state: row.recovery_state ?? null,
      note_code: noteCode,
      request_ids: Array.isArray(row.request_ids) ? row.request_ids : [],
      failed_check_count: failedCount,
      refusal_count: refusalCount,
    };
  });

  const selection = ergonomicsMod.selectUnresolvedBatchTests({
    batch_id: batchId,
    rows: normalizedRows,
    receipts_by_id: receiptsById,
  });

  if (selection.invalid_paths.length > 0) {
    stderr.write(`Saved batch ${batchId} contains unsafe scenario path(s): ${selection.invalid_paths.join(', ')}.\n`);
    return 2;
  }

  if (selection.all_passed) {
    const msg = `Batch ${batchId} has no unresolved or failed scenarios to retry. 0 AI calls.`;
    if (isJson) {
      stdout.write(
        `${JSON.stringify({
          batch: null,
          retried_from: batchId,
          repo: root,
          exit_code: 0,
          ai_calls: 0,
          retry_tests: [],
          passed_tests: selection.passed_tests,
          skipped_passed_tests: selection.passed_tests,
          reconciled_batch: reconcileResult,
          summary_line: msg,
        })}\n`,
      );
    } else {
      stdout.write(`${msg}\n`);
    }
    return 0;
  }

  // Also clear any other stale prior repo reservations before dispatching the retry batch.
  await autoReconcileStaleIfNeeded({
    cwd,
    options: ergoPlan.forwarded_options,
    ports,
    ergonomicsMod,
    excludeBatch: batchId,
  });

  stderr.write(
    `Retrying ${selection.retry_tests.length} non-passed scenario${selection.retry_tests.length === 1 ? '' : 's'} from batch ${batchId} (skipping ${selection.skipped_count} passed): ${selection.retry_tests.join(', ')}\n`,
  );

  if (isJson) {
    const capturedOut = captureStreamSink();
    const exitCode = await runCheck(
      {
        ...input,
        cwd: root,
        words: selection.retry_tests,
        options: { ...ergoPlan.forwarded_options },
        cache: false,
      },
      { ...ports, stdout: capturedOut, __skipAutoReconcile: true },
    );
    let parsed = null;
    try {
      parsed = capturedOut.text.trim() ? JSON.parse(capturedOut.text) : null;
    } catch {
      parsed = null;
    }
    if (isPlainObject(parsed)) {
      stdout.write(
        `${JSON.stringify({
          ...parsed,
          retried_from: batchId,
          skipped_passed_tests: selection.passed_tests,
          ...(reconcileResult ? { reconciled_batch: reconcileResult } : {}),
        })}\n`,
      );
    } else if (capturedOut.text) {
      stdout.write(capturedOut.text);
    }
    return exitCode;
  }

  return runCheck(
    {
      ...input,
      cwd: root,
      words: selection.retry_tests,
      options: { ...ergoPlan.forwarded_options },
      cache: false,
    },
    { ...ports, __skipAutoReconcile: true },
  );
}

function computeEligibleTargetedSlices(cwd, rawWords, rawOptions, ports, ergonomicsMod) {
  const eligible = new Map();
  if (!Array.isArray(rawWords) || rawWords.length === 0) return eligible;
  if (NON_EXEC_CHECK_FLAGS.some(flag => rawOptions[flag] !== undefined)) return eligible;
  if (rawOptions['--affected'] !== undefined || rawOptions['--journeys'] !== undefined) return eligible;

  const root = repoTopRoot(cwd);
  if (!root) return eligible;
  let found;
  try {
    found = findTests({ root, excludeFixtureProjects: false }, ports);
  } catch {
    return eligible;
  }
  if (!found?.tests?.length) return eligible;

  const normalized = normalizeSelectionWords(rawWords, cwd, root, found);
  const explicitScenarioPaths = normalized
    .map(w => (typeof w === 'string' ? w.replace(/^\.\//, '') : ''))
    .filter(w => w.endsWith('.json') && found.tests.some(t => t.path === w));
  if (explicitScenarioPaths.length === 0) return eligible;

  let sel;
  try {
    sel = selectTests(found, normalized);
  } catch {
    return eligible;
  }
  if (!sel?.selected?.length) return eligible;

  const explicitSet = new Set(explicitScenarioPaths);
  const byStory = new Map();
  for (const t of found.tests) {
    if (!t?.storyPath) continue;
    if (!byStory.has(t.storyPath)) byStory.set(t.storyPath, []);
    byStory.get(t.storyPath).push(t);
  }

  for (const test of sel.selected) {
    if (!explicitSet.has(test.path) || !test.storyPath || test.error) continue;
    const allForStory = byStory.get(test.storyPath) ?? [];
    if (allForStory.length < 2) continue;
    const siblings = allForStory.filter(s => s.path !== test.path && !s.error);
    if (!siblings.length) continue;

    let ownRow;
    try {
      ownRow = preflight({ root, found, selected: [test], allowMissingInterfaces: true }).rows?.[0];
    } catch {
      continue;
    }
    if (!ownRow || ownRow.refusals?.length || !ownRow.not_checked?.length) continue;
    const storyCriteria = Array.isArray(test.doc?.criteria) ? test.doc.criteria : [];
    const storyIds = storyCriteria.map(c => c?.id).filter(Boolean);
    if (!storyIds.length) continue;
    const idByText = new Map(storyCriteria.filter(c => c?.id && c?.text).map(c => [c.text, c.id]));
    const ownNotCheckedIds = new Set(ownRow.not_checked.map(item => item?.criterion_id).filter(Boolean));
    const ownCheckedIds = storyIds.filter(id => !ownNotCheckedIds.has(id));

    let sibRows;
    try {
      sibRows = preflight({ root, found, selected: siblings, allowMissingInterfaces: true }).rows ?? [];
    } catch {
      continue;
    }
    const siblingCheckedIds = new Set();
    for (const sib of siblings) {
      const sibRow = sibRows.find(r => r.test === sib.path);
      if (!sibRow || sibRow.refusals?.length || sibRow.native_only?.length) continue;
      const sibNotChecked = new Set((sibRow.not_checked ?? []).map(item => item?.criterion_id).filter(Boolean));
      for (const crit of Array.isArray(sib.doc?.criteria) ? sib.doc.criteria : []) {
        if (!crit?.id || sibNotChecked.has(crit.id)) continue;
        if (crit.text && idByText.has(crit.text)) siblingCheckedIds.add(idByText.get(crit.text));
        else if (!crit.text && storyIds.includes(crit.id)) siblingCheckedIds.add(crit.id);
      }
    }

    const classification = ergonomicsMod.classifyTargetedScenarioCriteria({
      explicit_scenario_paths: explicitScenarioPaths,
      target_test_path: test.path,
      story_criteria_ids: storyIds,
      own_checked_ids: ownCheckedIds,
      sibling_checked_ids: [...siblingCheckedIds],
    });
    if (classification.can_pass_as_targeted_slice && classification.sibling_covered_ids.length > 0) {
      eligible.set(test.path, classification);
    }
  }
  return eligible;
}

function promoteTargetedSliceSummary(summary, eligibleSlices, ports = {}) {
  if (!isPlainObject(summary) || !Array.isArray(summary.rows) || eligibleSlices.size === 0) {
    return { promoted: [], summary };
  }
  const promoted = [];
  const nextRows = summary.rows.map(row => {
    if (!isPlainObject(row) || !eligibleSlices.has(row.test)) return row;
    const cls = eligibleSlices.get(row.test);
    const allowedSiblingIds = new Set(cls.sibling_covered_ids);
    const isNotCheckedDowngrade =
      row.state === 'not run' &&
      row.reason?.code === 'criteria-not-checked' &&
      isPlainObject(row.checks) &&
      Number.isSafeInteger(row.checks.total) &&
      row.checks.total > 0 &&
      row.checks.passed === row.checks.total &&
      (!isPlainObject(row.criteria) || row.criteria.passed === cls.own_checked_count) &&
      (!Array.isArray(row.failed_checks) || row.failed_checks.length === 0) &&
      (!Array.isArray(row.refusals) || row.refusals.length === 0) &&
      Array.isArray(row.not_checked) &&
      row.not_checked.length > 0 &&
      row.not_checked.every(item => typeof item?.criterion_id === 'string' && allowedSiblingIds.has(item.criterion_id));
    if (!isNotCheckedDowngrade) return row;

    promoted.push(row.test);
    const { not_checked: siblingCovered, own_not_checked: _dropOwnNotChecked, ...rest } = row;
    const updatedRow = {
      ...rest,
      state: 'passed',
      reason: null,
      targeted_scenario: true,
      sibling_covered_criteria: siblingCovered,
      ...(isPlainObject(row.criteria)
        ? { criteria: { passed: cls.own_checked_count, total: cls.own_checked_count } }
        : {}),
      ...(Array.isArray(row.criterion_coverage)
        ? {
            criterion_coverage: row.criterion_coverage.filter(
              item => !(typeof item?.criterion_id === 'string' && allowedSiblingIds.has(item.criterion_id)),
            ),
          }
        : {}),
    };
    if (typeof row.summary_line === 'string') {
      updatedRow.summary_line = summaryLine([updatedRow], updatedRow.story ?? null, ports);
    }
    return updatedRow;
  });
  if (promoted.length === 0) return { promoted: [], summary };

  const exitCode = exitCodeFor(nextRows);
  const nextSummaryLine = summaryLine(nextRows, null, ports);
  const nextCheckScope = isPlainObject(summary.check_plan)
    ? checkPlanResults(summary.check_plan, nextRows)
    : summary.check_scope;

  return {
    promoted,
    exitCode,
    summary: {
      ...summary,
      exit_code: exitCode,
      summary_line: nextSummaryLine,
      rows: nextRows,
      ...(nextCheckScope !== undefined ? { check_scope: nextCheckScope } : {}),
    },
  };
}

export async function runCheck(input = {}, ports = {}) {
  const initialCwd = input?.cwd ?? process.cwd();
  const validatedLiveLocal = validateLiveLocalOptions(input?.options ?? {}, 'check', initialCwd, ports.stderr ?? process.stderr);
  if (validatedLiveLocal.errorCode !== undefined) return validatedLiveLocal.errorCode;
  const rawOptions = validatedLiveLocal.options;
  const normalizedInput = rawOptions === (input?.options ?? {}) ? input : { ...input, options: rawOptions };
  if (rawOptions['--emit-v1'] && rawOptions['--bind-criteria']) {
    const stderr = ports.stderr ?? process.stderr;
    stderr.write('Use either --emit-v1 or --bind-criteria, not both.\n');
    return 2;
  }
  if (rawOptions['--write'] && !rawOptions['--emit-v1']) {
    const stderr = ports.stderr ?? process.stderr;
    stderr.write('--write is only accepted with pdd lint --emit-v1.\n');
    return 2;
  }
  if (rawOptions['--emit-v1']) {
    return runEmitV1(normalizedInput, ports);
  }
  if (rawOptions['--bind-criteria']) {
    return runBindCriteria(normalizedInput, ports);
  }
  const needsRuntimeStateWrite = !(
    rawOptions['--files'] === true ||
    rawOptions['--explain-bindings'] === true ||
    rawOptions['--screen'] !== undefined ||
    rawOptions['--read'] !== undefined ||
    rawOptions['--reconcile'] !== undefined ||
    rawOptions['--reconcile-stale'] !== undefined
  );
  const statePrep = prepareRuntimeStateEnv({
    env: ports.env ?? process.env,
    cwd: initialCwd,
    needsWrite: needsRuntimeStateWrite,
    stderr: ports.stderr ?? process.stderr,
    quiet: rawOptions['--json'] === true,
  });
  if (statePrep.error) {
    (ports.stderr ?? process.stderr).write(`${statePrep.error.message}\n`);
    return statePrep.error.exitCode;
  }
  const statePorts = statePrep.fellBack ? { ...ports, env: statePrep.env } : ports;

  if (rawOptions['--reconcile'] !== undefined) {
    return runCheckReconcileCommand(normalizedInput, statePorts);
  }
  if (rawOptions['--reconcile-stale'] !== undefined) {
    return runCheckReconcileStaleCommand(normalizedInput, statePorts);
  }
  const words = commandWords(input);
  const ergonomicsMod = await import('./core/test-ergonomics.mjs');
  const ergoPlan = ergonomicsMod.planTestErgonomicsOptions({ words, options: rawOptions });
  if (ergoPlan.mode === 'invalid') {
    const stderr = statePorts.stderr ?? process.stderr;
    stderr.write(`${ergoPlan.error}\n`);
    return 2;
  }
  if (ergoPlan.mode === 'affected-files') {
    return runAffectedFilesDryRun(input, statePorts);
  }
  if (ergoPlan.mode === 'retry-unresolved') {
    return runRetryUnresolvedCommand(input, ergoPlan, statePorts, ergonomicsMod);
  }
  if (
    rawOptions['--affected'] !== undefined &&
    (rawOptions['--affected'] !== true ||
      words.length > 0 ||
      Object.keys(rawOptions)
        .filter(key => rawOptions[key] !== undefined)
        .some(key => !AFFECTED_ALLOWED_EXEC_FLAGS.has(key)))
  ) {
    const stderr = ports.stderr ?? process.stderr;
    stderr.write(
      '--affected accepts no Stories and only --files, --app-map, --cache-clear, --fresh, --json, --details, --timeout, --batch-timeout, --max-calls, --max-total-calls and --no-restart-replacement.\n',
    );
    return 2;
  }
  const freshRequested = rawOptions['--fresh'] !== undefined;
  if (freshRequested) {
    const stderr = ports.stderr ?? process.stderr;
    if (rawOptions['--fresh'] !== true) {
      stderr.write('--fresh takes no value.\n');
      return 2;
    }
    if (FRESH_INCOMPATIBLE_CHECK_FLAGS.some(flag => rawOptions[flag] !== undefined)) {
      stderr.write('This mix of options does not work together. Run pdd test --help.\n');
      return 2;
    }
  }
  const cwdForPre = input?.cwd ?? process.cwd();
  await autoReconcileStaleIfNeeded({
    cwd: cwdForPre,
    options: rawOptions,
    ports: statePorts,
    ergonomicsMod,
  });
  const screenRequested = rawOptions['--screen'] !== undefined;
  const nativeLintRequested = rawOptions['--lint'] === true && words.length > 0;
  const skipLintModules =
    screenRequested ||
    rawOptions['--read'] !== undefined ||
    rawOptions['--retry'] !== undefined ||
    rawOptions['--reconcile-stale'] !== undefined ||
    rawOptions['--request'] !== undefined ||
    rawOptions['--explain-bindings'] !== undefined;

  const [
    ,
    { headerPrompts, isTestOwnedPath, resolveOwners },
    lintMods,
    screenMod,
  ] = await Promise.all([
    import('./secret-redaction.mjs'),
    import('./file-owner.mjs'),
    skipLintModules
      ? Promise.resolve(null)
      : Promise.all([import('./svg-layout.mjs'), import('./repo-hygiene-lint.mjs')]),
    screenRequested ? import('./screen-compare.mjs') : Promise.resolve(null),
  ]);
  let env = statePorts.env ?? process.env;
  const client = input?.client
    ? { ...input.client, version: input.client.version ?? clientVersion() }
    : { version: clientVersion() };
  const effectiveOptions = { ...rawOptions };
  if (freshRequested && effectiveOptions['--affected'] === true) {
    delete effectiveOptions['--fresh'];
  }
  const effectiveInput = {
    ...normalizedInput,
    options: effectiveOptions,
    client,
  };
  const cwd = effectiveInput?.cwd ?? process.cwd();
  const lazyOverlay = { cwd, ports: statePorts, map: undefined };

  const { onProjectLintResult, __skipAutoReconcile: _ignoreSkipAutoReconcile, autoReconcileTimeoutMs: _ignoreTimeout, ...rawForwardPorts } = statePorts;
  const forwardPorts = await withLiveLocalPorts(effectiveInput, rawForwardPorts);
  const defaultLintSvgLayouts = lintMods
    ? arg => {
        const [{ lintSvgLayouts }, { lintRepoProject, resolveLintScope }] = lintMods;
        let project;
        let svgWarnings;
        if (words.length > 0 && arg?.root && Array.isArray(arg?.files)) {
          const scope = resolveLintScope({ root: arg.root, cwd, files: arg.files, words });
          if (scope.unmatched.length === 0) {
            if (Array.isArray(arg.promptPaths)) {
              for (const p of arg.promptPaths) if (typeof p === 'string' && p.endsWith('.prompt.md')) scope.prompts.add(p);
            }
            project = lintRepoProject({ root: arg.root, files: scope.effectiveFiles, scope });
            if (typeof onProjectLintResult === 'function') onProjectLintResult(project);
            svgWarnings = lintSvgLayouts({
              root: arg.root,
              files: scope.effectiveFiles,
              promptPaths: [...scope.prompts].sort(),
              appMapPaths: [...scope.appMaps].sort(),
              scenarioPaths: [...scope.scenarios].sort(),
            });
          } else {
            project = lintRepoProject(arg);
            if (typeof onProjectLintResult === 'function') onProjectLintResult(project);
            svgWarnings = lintSvgLayouts(arg);
          }
        } else {
          project = lintRepoProject(arg);
          if (typeof onProjectLintResult === 'function' && arg?.promptPaths === undefined && arg?.tests === undefined) {
            onProjectLintResult(project);
          }
          svgWarnings = lintSvgLayouts(arg);
        }
        return [
          ...svgWarnings,
          ...project.warnings,
          ...lintShortScenarioFiles(arg?.root, forwardPorts, {
            checkCriteriaBindings: rawOptions['--local'] === true,
            includeRawComplexity: rawOptions['--lint'] === true,
            words,
            cwd,
          }),
        ];
      }
    : undefined;
  return withScenarioOverlay(lazyOverlay, async () => {
    const eligibleTargetedSlices = computeEligibleTargetedSlices(cwd, words, rawOptions, forwardPorts, ergonomicsMod);
    const realStdout = forwardPorts.stdout ?? process.stdout;
    const realStderr = forwardPorts.stderr ?? process.stderr;
    const isJson = rawOptions['--json'] === true;
    // #3738: JSON output is held so uncited prompt clauses can join it; text output streams as before.
    const capturedStdout = eligibleTargetedSlices.size > 0 || isJson ? captureStreamSink() : null;
    let observedBatchId = null;
    const observedStderr =
      eligibleTargetedSlices.size > 0 || !isJson
        ? Object.assign(Object.create(realStderr), {
            ...(realStderr.isTTY !== undefined ? { isTTY: realStderr.isTTY } : {}),
            write(chunk, ...rest) {
              const text =
                typeof chunk === 'string'
                  ? chunk
                  : Buffer.isBuffer(chunk) || chunk instanceof Uint8Array
                    ? Buffer.from(chunk).toString('utf8')
                    : String(chunk);
              const m = /pdd test --read (\d{8}-\d{6}-[a-z0-9]{4})/.exec(text);
              if (m) observedBatchId = m[1];
              return realStderr.write(chunk, ...rest);
            },
          })
        : null;

    const checkPorts = seamRuntimePorts(
      withPortDefaults(withEligibilityDefault(forwardPorts, lazyEvidenceEligibility), {
        headerPrompts,
        isTestOwnedPath,
        promptClaims: () => [],
        resolveOwners,
        allRuns: lazyAllRuns,
        workflowBaseSha: ({ root, env: runEnv }) =>
          resolveWorkflowBaseSha({ root, env: runEnv ?? env, allRunsPort: forwardPorts.allRuns ?? lazyAllRuns }),
        ...(nativeLintRequested
          ? {
              assessNativeEvidence: () => ({ ok: false, state: 'unavailable', storyNativeProof: 'none', reason: 'Verify native Stories locally with `pdd prove`.' }),
              usableResult: () => false,
              resultLines: () => [],
            }
          : {}),
        ...(defaultLintSvgLayouts ? { lintSvgLayouts: defaultLintSvgLayouts } : {}),
        ...(screenMod
          ? {
              compareScreen: screenMod.compareScreen,
              formatScreenComparison: screenMod.formatScreenComparison,
            }
          : {}),
        redaction: seamRedaction(forwardPorts),
      }),
      { cwd },
    );
    const summaryLabel = checkPorts.promptTestsLabel ?? PROMPT_TESTS_LABEL;
    const lineIsBatchSummary = lineText =>
      lineText.startsWith(`${summaryLabel}:`) || lineText.startsWith(`${summaryLabel} (`);
    const hasBatchSummaryLine = text =>
      typeof text === 'string' && text.split('\n').some(lineIsBatchSummary);
    let stdoutRenderedBatch = false;
    let stdoutLineTail = '';
    const observedStdout = !capturedStdout
      ? Object.assign(Object.create(realStdout), {
          ...(realStdout.isTTY !== undefined ? { isTTY: realStdout.isTTY } : {}),
          write(chunk, ...rest) {
            if (!stdoutRenderedBatch && chunk !== undefined && chunk !== null) {
              const text =
                typeof chunk === 'string'
                  ? chunk
                  : Buffer.isBuffer(chunk) || chunk instanceof Uint8Array
                    ? Buffer.from(chunk).toString('utf8')
                    : String(chunk);
              if (text.length > 0) {
                const combined = stdoutLineTail + text;
                const parts = combined.split('\n');
                stdoutLineTail = parts.pop() ?? '';
                if (stdoutLineTail.length > 256) stdoutLineTail = stdoutLineTail.slice(0, 256);
                if (parts.some(lineIsBatchSummary) || lineIsBatchSummary(stdoutLineTail)) {
                  stdoutRenderedBatch = true;
                  stdoutLineTail = '';
                }
              }
            }
            return realStdout.write(chunk, ...rest);
          },
        })
      : null;
    if (capturedStdout) checkPorts.stdout = capturedStdout;
    else if (observedStdout) checkPorts.stdout = observedStdout;
    if (observedStderr) checkPorts.stderr = observedStderr;
    if (freshRequested) {
      // Bypass local pass cache reuse across all modes (including --lf --fresh, --affected --fresh,
      // --journeys --fresh) while preserving --lf failure lookup, unselected cached passes, and fresh writeback.
      checkPorts.env = { ...(checkPorts.env ?? env), CI: '1' };
      if (typeof checkPorts.fetch === 'function') {
        checkPorts.fetch = wrapFetchForFresh(checkPorts.fetch, pathname => pathname === '/v1/check');
      }
    }
    attachRunCheckThrottleBackoff(checkPorts, forwardPorts);
    const usesRemoteLazyProbe = !(
      rawOptions['--local'] === true ||
      rawOptions['--files'] === true ||
      rawOptions['--explain-bindings'] === true ||
      rawOptions['--screen'] !== undefined ||
      rawOptions['--read'] !== undefined ||
      rawOptions['--request'] !== undefined ||
      rawOptions['--retry'] !== undefined ||
      rawOptions['--reconcile'] !== undefined ||
      rawOptions['--reconcile-stale'] !== undefined
    );
    if (usesRemoteLazyProbe) {
      checkPorts.gh = wrapGhForLazyAuthStop(forwardPorts, { cwd, env: checkPorts.env ?? env, doorMode: false });
    }
    let code;
    try {
      code = await runtimeRunCheck(effectiveInput, checkPorts);
    } catch (error) {
      if (error instanceof SeamAuthStop) {
        realStderr.write(`${error.message}\n`);
        if (rawOptions['--affected'] === true) realStderr.write(`${AFFECTED_DISCLAIMER}\n`);
        if (isJson) {
          realStdout.write(`${JSON.stringify({
            batch: null,
            exit_code: error.exitCode,
            lint_state: 'not run',
            overall: 'not_run',
            message: error.message,
            rows: [],
            problems: [],
            warnings: [],
          })}\n`);
        }
        return error.exitCode;
      }
      if (!statePrep.fellBack && isRuntimeStateMkdirError(error, statePrep.defaultDir)) {
        const retryPrep = prepareRuntimeStateEnv({
          env: statePorts.env ?? process.env,
          cwd,
          needsWrite: true,
          forceFallback: true,
          stderr: realStderr,
          quiet: isJson,
        });
        if (retryPrep.error) {
          realStderr.write(`${retryPrep.error.message}\n`);
          return retryPrep.error.exitCode;
        }
        env = retryPrep.env;
        checkPorts.env = freshRequested ? { ...retryPrep.env, CI: '1' } : retryPrep.env;
        if (usesRemoteLazyProbe) {
          checkPorts.gh = wrapGhForLazyAuthStop(forwardPorts, { cwd, env: checkPorts.env, doorMode: false });
        }
        try {
          code = await runtimeRunCheck(effectiveInput, checkPorts);
        } catch (retryError) {
          if (retryError instanceof SeamAuthStop) {
            realStderr.write(`${retryError.message}\n`);
            if (rawOptions['--affected'] === true) realStderr.write(`${AFFECTED_DISCLAIMER}\n`);
            if (isJson) {
              realStdout.write(`${JSON.stringify({
                batch: null,
                exit_code: retryError.exitCode,
                lint_state: 'not run',
                overall: 'not_run',
                message: retryError.message,
                rows: [],
                problems: [],
                warnings: [],
              })}\n`);
            }
            return retryError.exitCode;
          }
          throw retryError;
        }
      } else {
        throw error;
      }
    }
    const isNonBatchMode =
      rawOptions['--local'] !== undefined ||
      rawOptions['--files'] !== undefined ||
      rawOptions['--explain-bindings'] !== undefined ||
      rawOptions['--request'] !== undefined ||
      rawOptions['--lint'] !== undefined ||
      rawOptions['--screen'] !== undefined ||
      rawOptions['--reconcile'] !== undefined ||
      rawOptions['--reconcile-stale'] !== undefined;
    if (!capturedStdout && (code === 2 || code === 5 || !stdoutRenderedBatch || isNonBatchMode)) {
      return code;
    }
    const root = repoTopRoot(cwd);
    const state = root ? resolveRuntimeStateDir(env, root) : { dir: null, error: null };
    const resolveTextBatchId = () => {
      if (isNonBatchMode) return null;
      if (rawOptions['--read'] !== undefined) {
        if (words.length === 0) return readRepoLastBatch(state.dir, root);
        if (words.length === 1 && BATCH_RE.test(String(words[0]))) return String(words[0]);
        return null;
      }
      if (rawOptions['--retry'] !== undefined) {
        const retryTarget = rawOptions['--retry'];
        if (typeof retryTarget === 'string' && BATCH_RE.test(retryTarget)) return retryTarget;
        return null;
      }
      return observedBatchId;
    };
    const details = rawOptions['--details'] === true;
    const writeUncitedText = async (batchId, rendered) => {
      if (code === 2 || code === 5 || !rendered || hasSavedSummaryError(state.dir, batchId)) return;
      const result = await uncitedClausesForBatch(state.dir, batchId, root);
      if (!result) return;
      const { uncitedClauseLines } = await import('./core/uncited-clauses.mjs');
      for (const lineText of uncitedClauseLines(result, { details })) realStdout.write(`${lineText}\n`);
    };
    const withUncitedJson = async summaryObject => {
      if (code === 2 || code === 5) return summaryObject;
      if (
        !isPlainObject(summaryObject) ||
        !Array.isArray(summaryObject.rows) ||
        summaryObject.rows.length === 0 ||
        typeof summaryObject.batch !== 'string' ||
        typeof summaryObject.message === 'string'
      ) return summaryObject;
      const result = await uncitedClausesForBatch(state.dir, summaryObject.batch, root);
      if (!result) return summaryObject;
      return { ...summaryObject, uncited_clauses: result.uncited, clause_citations: { total: result.total, cited: result.cited, not_counted: result.not_counted } };
    };
    if (!capturedStdout) {
      await writeUncitedText(resolveTextBatchId(), stdoutRenderedBatch);
      return code;
    }

    let summary = null;
    if (isJson && capturedStdout.text.trim()) {
      try {
        summary = JSON.parse(capturedStdout.text);
      } catch {
        summary = null;
      }
    } else if (observedBatchId && state.dir) {
      const sumPath = join(state.dir, 'batches', observedBatchId, 'summary.json');
      if (isSafeRegularJsonFile(sumPath, 16 * 1024 * 1024)) {
        try {
          summary = JSON.parse(initialReadFileSync(sumPath, 'utf8'));
        } catch {
          summary = null;
        }
      }
    }

    const fillMissingRefusalFields = doc => {
      if (!isPlainObject(doc) || !Array.isArray(doc.rows)) return doc;
      let changed = false;
      const rows = doc.rows.map(row => {
        if (!isPlainObject(row) || !Array.isArray(row.refusals)) return row;
        let rowChanged = false;
        const refusals = row.refusals.map(item => {
          if (
            isPlainObject(item) &&
            (item.field === null || item.field === undefined) &&
            typeof item.section === 'string' &&
            item.section.trim() &&
            (item.code === 'invalid-request' || (typeof item.engine_message === 'string' && item.engine_message.trim()))
          ) {
            rowChanged = true;
            return { ...item, field: item.section };
          }
          return item;
        });
        if (!rowChanged) return row;
        changed = true;
        return { ...row, refusals };
      });
      return changed ? { ...doc, rows } : doc;
    };

    const promotedRes = promoteTargetedSliceSummary(summary, eligibleTargetedSlices, checkPorts);
    if (promotedRes.promoted.length === 0) {
      if (isJson && isPlainObject(summary)) {
        const normalized = fillMissingRefusalFields(summary);
        const joined = await withUncitedJson(normalized);
        realStdout.write(joined === summary ? capturedStdout.text : `${JSON.stringify(joined)}\n`);
      } else {
        if (capturedStdout.text) realStdout.write(capturedStdout.text);
        if (!isJson) await writeUncitedText(resolveTextBatchId(), hasBatchSummaryLine(capturedStdout.text));
      }
      return code;
    }

    const batchForSave = promotedRes.summary?.batch ?? observedBatchId;
    if (batchForSave && BATCH_RE.test(batchForSave) && state.dir) {
      const batchFolder = join(state.dir, 'batches', batchForSave);
      let safeFolder = false;
      try {
        const folderStat = initialLstatSync(batchFolder);
        safeFolder = !folderStat.isSymbolicLink() && folderStat.isDirectory();
      } catch {
        safeFolder = false;
      }
      if (safeFolder) {
        const sumPath = join(batchFolder, 'summary.json');
        if (isSafeRegularJsonFile(sumPath, 16 * 1024 * 1024)) {
          try {
            writeFileAtomically(sumPath, `${JSON.stringify(promotedRes.summary, null, 2)}\n`);
          } catch {
            /* Preserve exit outcome even if summary update fails. */
          }
        }
        const batchPath = join(batchFolder, 'batch.json');
        if (isSafeRegularJsonFile(batchPath, 16 * 1024 * 1024)) {
          try {
            const savedBatch = JSON.parse(initialReadFileSync(batchPath, 'utf8'));
            if (isPlainObject(savedBatch) && Array.isArray(savedBatch.rows)) {
              const promotedByTest = new Map(
                promotedRes.summary.rows
                  .filter(r => isPlainObject(r) && promotedRes.promoted.includes(r.test))
                  .map(r => [r.test, r]),
              );
              let batchMutated = false;
              const nextBatchRows = savedBatch.rows.map(bRow => {
                if (!isPlainObject(bRow) || !promotedByTest.has(bRow.test)) return bRow;
                const pRow = promotedByTest.get(bRow.test);
                const {
                  not_checked: _dropNotChecked,
                  own_not_checked: _dropOwnNotChecked,
                  ...restBatchRow
                } = bRow;
                batchMutated = true;
                return {
                  ...restBatchRow,
                  state: 'passed',
                  recovery_state: 'passed',
                  reason: null,
                  note: null,
                  targeted_scenario: true,
                  sibling_covered_criteria: pRow.sibling_covered_criteria ?? [],
                  ...(isPlainObject(pRow.criteria) ? { criteria: pRow.criteria } : {}),
                };
              });
              if (batchMutated) {
                writeFileAtomically(batchPath, `${JSON.stringify({ ...savedBatch, rows: nextBatchRows }, null, 2)}\n`);
              }
            }
          } catch {
            /* Preserve exit outcome even if batch.json update fails. */
          }
        }
      }
    }

    if (isJson) {
      realStdout.write(`${JSON.stringify(await withUncitedJson(promotedRes.summary))}\n`);
    } else {
      const rendered = renderText(
        {
          batch: batchForSave,
          rows: promotedRes.summary.rows,
          coverage: promotedRes.summary.coverage,
          warnings: Array.isArray(promotedRes.summary.warnings) ? promotedRes.summary.warnings : [],
          details: rawOptions['--details'] === true,
          timeoutMin: rawOptions['--timeout'] ?? null,
          batchTimeoutMin: rawOptions['--batch-timeout'] ?? null,
          exitCode: promotedRes.exitCode,
          now: typeof forwardPorts.now === 'function' ? forwardPorts.now() : Date.now(),
        },
        checkPorts,
      );
      realStdout.write(rendered);
      if (promotedRes.summary.check_scope) {
        for (const lineText of checkPlanResultLines(promotedRes.summary.check_scope)) {
          realStdout.write(`${lineText}\n`);
        }
      }
      await writeUncitedText(batchForSave, true);
    }
    realStderr.write(
      `Note: targeted scenario${promotedRes.promoted.length === 1 ? '' : 's'} ${promotedRes.promoted.join(', ')} passed own checks (remaining Story criteria are covered by sibling scenarios; run the full Story for a complete Story pass).\n`,
    );
    return promotedRes.exitCode;
  });
}

export async function createLocalCommandBridge(input, ports = {}) {
  return runtimeCreateLocalCommandBridge(
    input,
    await withLiveLocalPorts({ ...input, options: { '--live-local': true } }, ports),
  );
}

export async function askAgent(input = {}, ports = {}) {
  const explicitRun = input?.run ?? ports.run ?? ports.runAgentProcess ?? ports.agents?.run;
  const run = explicitRun ?? (await import('./shared/agent-process.mjs')).runAgentProcess;
  return runtimeAskAgent({ ...input, run }, ports);
}

const PLAIN_PROSE_UI_MAX_BYTES = 2 * 1024 * 1024;
const DIRECT_PROMPT_STDERR_LIMIT = 4096;
const REOPEN_FALLBACK_LINE_LIMIT = 64;
const PLAIN_PROSE_RENDER_RE = /(?:\brender\s*\(|`(?:(?:sync|async)\s+)?render(?:\s*\([^)]*\))?`|^#{2,4}\s+render\b)/im;
const PLAIN_PROSE_HANDLE_EVENT_RE = /(?:\bhandle_event\s*\(|`(?:(?:sync|async)\s+)?handle_event(?:\s*\([^)]*\))?`|^#{2,4}\s+handle_event\b)/im;
const PLAIN_PROSE_CLI_ARGV_RE = /\bargv\b/;
const PLAIN_PROSE_CLI_EXIT_RE = /\bexit_code\b/;
const PLAIN_PROSE_HTTP_RE = /\bHTTP\s+(?:GET|HEAD|POST|PUT|PATCH|DELETE|OPTIONS)\s+\//;
const HTTP_TITLE_RE = /^HTTP (?:GET|HEAD|POST|PUT|PATCH|DELETE|OPTIONS) \/\S*$/;
const REOPEN_TAB_CONFLICT_RE = /--tab\b[^\n]*new/i;
const TRY_STARTUP_DONE_RE = /https?:\/\/\S+\/s\/\S+|Try budget \d+|Connecting your agent to the Try page/i;
const FORM_TAB_NOTICE = "This Story's operation takes typed input, so it opens on the Form tab.";

let cachedNativePlainProseUiSupport;
function runtimeClientSupportsPlainProseUi() {
  if (cachedNativePlainProseUiSupport !== undefined) return cachedNativePlainProseUiSupport;
  try {
    const info = typeof version === 'function' ? version() : null;
    cachedNativePlainProseUiSupport = Boolean(
      (Array.isArray(info?.features) &&
        info.features.some(f =>
          ['plain-prose-ui', 'plain-prose-ui-screen', 'single-prompt-try', 'single-prompt-simulate', 'hybrid-ui'].includes(f),
        )) ||
        info?.capabilities?.plainProseUi === true ||
        info?.capabilities?.plainProseUiScreen === true ||
        info?.capabilities?.singlePromptTry === true,
    );
    return cachedNativePlainProseUiSupport;
  } catch {
    cachedNativePlainProseUiSupport = false;
    return false;
  }
}

function isPlainProseHybridUiPrompt(source) {
  if (typeof source !== 'string' || !source || interfaceBlocks(source).length > 0) return false;
  return PLAIN_PROSE_RENDER_RE.test(source) && PLAIN_PROSE_HANDLE_EVENT_RE.test(source);
}

function promptEntryHasCliOrHttpDoor(realRoot, visible, entryPath, promptSource, operation) {
  const blocks = interfaceBlocks(promptSource);
  if (!blocks.length) {
    if (operation === 'main' && PLAIN_PROSE_CLI_ARGV_RE.test(promptSource) && PLAIN_PROSE_CLI_EXIT_RE.test(promptSource)) {
      return true;
    }
    if (PLAIN_PROSE_HTTP_RE.test(promptSource)) {
      return true;
    }
    return false;
  }
  let iface = null;
  try {
    iface = readPrompt(realRoot, visible, entryPath)?.interface ?? null;
  } catch {
    iface = null;
  }
  if (!iface) {
    try {
      iface = JSON.parse(blocks[0][1]);
    } catch {
      return false;
    }
  }
  const entries = Array.isArray(iface?.entries) ? iface.entries : [];
  const conventions = Array.isArray(iface?.conventions) ? iface.conventions : [];
  const index = entries.findIndex(entry => entry?.operation === operation);
  if (index < 0) return false;
  const entry = entries[index];
  if (
    ['input_schema', 'result_schema'].every(name =>
      conventions.some(c => c?.path === `/entries/${index}/${name}` && c.convention === 'cli'),
    )
  ) {
    return true;
  }
  if (typeof entry?.input_schema?.title === 'string' && HTTP_TITLE_RE.test(entry.input_schema.title)) {
    return true;
  }
  return false;
}

function hasSavedTryRecord(realRoot, tests, rawWords, env = process.env) {
  try {
    const stateDir = resolve(env?.PDD_STATE_DIR || join(env?.HOME || homedir(), '.pdd', 'runtime'));
    const repoKey = createHash('sha256').update(realRoot).digest('hex').slice(0, 16);
    const repoFile = join(stateDir, 'repos', `${repoKey}.json`);
    const st = initialLstatSync(repoFile);
    if (st.isSymbolicLink() || !st.isFile()) return false;
    const saved = JSON.parse(initialReadFileSync(repoFile, 'utf8'));
    const tries = saved?.tries;
    if (!tries || typeof tries !== 'object' || Array.isArray(tries)) return false;
    if (!rawWords.length) {
      if (
        Object.values(tries).some(
          v => v && typeof v === 'object' && v.simulation_scope && typeof v.simulation_scope === 'object' && !Array.isArray(v.simulation_scope),
        )
      ) {
        return true;
      }
      const seed = [...tests].sort((a, b) => String(a?.path ?? '').localeCompare(String(b?.path ?? '')))[0];
      return typeof seed?.path === 'string' && Boolean(tries[seed.path]);
    }
    return tests.some(item => typeof item?.path === 'string' && Boolean(tries[item.path]));
  } catch {
    return false;
  }
}

function wrapFilteredStream(baseStream, shouldSuppress) {
  const target = baseStream;
  return Object.assign(Object.create(target), {
    ...(target.isTTY !== undefined ? { isTTY: target.isTTY } : {}),
    write(chunk, ...rest) {
      const text =
        typeof chunk === 'string'
          ? chunk
          : Buffer.isBuffer(chunk) || chunk instanceof Uint8Array
            ? Buffer.from(chunk).toString('utf8')
            : String(chunk);
      if (shouldSuppress(text)) {
        const cb = rest.find(arg => typeof arg === 'function');
        if (cb) cb();
        return true;
      }
      return target.write(chunk, ...rest);
    },
  });
}

function classifyPlainProseScreenTab(input, cwd, ports, lazyOverlay) {
  const opts = input?.options ?? {};
  if (
    opts['--tab'] !== undefined ||
    opts['--cli'] ||
    opts['--shell'] ||
    opts['--serve'] !== undefined ||
    opts['--allow-origins'] !== undefined ||
    opts['--trust-proxy'] !== undefined ||
    opts['--serve-token'] !== undefined ||
    opts['--serve-header'] !== undefined ||
    opts['--stop'] ||
    opts['--save-last'] ||
    opts['--product'] ||
    opts['--app-map'] !== undefined
  ) {
    return 'none';
  }
  try {
    const root = repoTopRoot(cwd);
    if (!root) return 'none';
    const rawWords = Array.isArray(input?.words) ? input.words : [];
    const found = withScenarioOverlay(lazyOverlay, () =>
      findTests({ root, cwd, excludeFixtureProjects: rawWords.length === 0 }, ports),
    );
    if (!found?.visible || found.visible.has('app-map.json') || found.visible.has('app/app-map.json')) {
      return 'none';
    }
    const realRoot = realpathSync(root);
    const realCwd = realpathSync(cwd);
    const normalizedWords = rawWords.map(word => {
      if (typeof word !== 'string' || !word) return word;
      if (realCwd === realRoot && !word.startsWith('/') && !word.includes('\\')) return word;
      const candidate = resolve(realCwd, word);
      const rel = relative(realRoot, candidate).split(sep).join('/');
      const withinRepo = rel !== '..' && !rel.startsWith('../');
      if (!withinRepo) return word;
      if (rel && (found.visible.has(rel) || found.tests?.some(t => t.path === rel || t.storyPath === rel))) {
        return rel;
      }
      try {
        if (initialStatSync(candidate).isDirectory()) return rel || '.';
      } catch { /* keep original word */ }
      return word;
    });
    const selectedResult = normalizedWords.length ? selectTests(found, normalizedWords) : null;
    const tests = normalizedWords.length
      ? (Array.isArray(selectedResult) ? selectedResult : selectedResult?.selected ?? [])
      : (found.tests ?? []);
    if (!tests.length) return 'none';

    const promptCache = new Map();
    const readSafeVisiblePrompt = rel => {
      if (promptCache.has(rel)) return promptCache.get(rel);
      let text = null;
      try {
        if (
          typeof rel === 'string' &&
          rel.endsWith('.prompt.md') &&
          !rel.startsWith('/') &&
          !rel.includes('\\') &&
          found.visible.has(rel)
        ) {
          const full = resolve(realRoot, rel);
          if (full.startsWith(`${realRoot}${sep}`)) {
            const lst = initialLstatSync(full);
            if (!lst.isSymbolicLink() && lst.isFile() && lst.size <= PLAIN_PROSE_UI_MAX_BYTES) {
              const realFull = realpathSync(full);
              if (realFull.startsWith(`${realRoot}${sep}`)) {
                text = initialReadFileSync(realFull, 'utf8');
              }
            }
          }
        }
      } catch {
        text = null;
      }
      promptCache.set(rel, text);
      return text;
    };

    let sawPlainProseUiStep = false;
    let sawCoarsePlainProseUiFalsePositive = false;
    for (const item of tests) {
      if (Array.isArray(item?.doc?.app_maps) && item.doc.app_maps.length > 0) return 'none';
      const steps = Array.isArray(item?.doc?.steps) ? item.doc.steps : [];
      for (const step of steps) {
        const entryPath = typeof step?.entry_path === 'string' ? step.entry_path : '';
        const op = typeof step?.operation === 'string' ? step.operation : '';
        if (!entryPath || !op) continue;
        const promptSource = readSafeVisiblePrompt(entryPath);
        if (promptSource === null) continue;
        if (promptEntryHasCliOrHttpDoor(realRoot, found.visible, entryPath, promptSource, op)) return 'none';
        if ((op === 'render' || op === 'handle_event') && isPlainProseHybridUiPrompt(promptSource)) {
          sawPlainProseUiStep = true;
        } else if (
          interfaceBlocks(promptSource).length === 0 &&
          !promptSource.includes('<summary>Runtime interface</summary>') &&
          !promptSource.includes('<pdd-interface>')
        ) {
          const low = promptSource.toLowerCase();
          if (low.includes('render') || low.includes('<main') || low.includes('html') || low.includes('data-pdd-op')) {
            sawCoarsePlainProseUiFalsePositive = true;
          }
        }
      }
    }
    if (!sawPlainProseUiStep) {
      if (sawCoarsePlainProseUiFalsePositive) {
        if (!opts['--new'] && hasSavedTryRecord(realRoot, tests, rawWords, ports?.env ?? process.env)) {
          return 'none';
        }
        return 'inject-call';
      }
      return 'none';
    }
    if (!opts['--new'] && hasSavedTryRecord(realRoot, tests, rawWords, ports?.env ?? process.env)) {
      return 'reopen';
    }
    return 'inject';
  } catch {
    return 'none';
  }
}

export async function runTry(input = {}, ports = {}) {
  const { runTry: rawTryOverride, ...rawForwardPorts } = ports;
  const cwd = input?.cwd ?? process.cwd();
  const validatedLiveLocal = validateLiveLocalOptions(input?.options ?? {}, 'try', cwd, rawForwardPorts.stderr ?? process.stderr);
  if (validatedLiveLocal.errorCode !== undefined) return validatedLiveLocal.errorCode;
  const opts = validatedLiveLocal.options;
  const normalizedInput = opts === (input?.options ?? {}) ? input : { ...input, options: opts };
  const freshRequested = opts['--fresh'] !== undefined;
  const words = commandWords(normalizedInput);
  if (opts['--live-local'] === true && words.some(isStandaloneProgramTarget)) {
    (rawForwardPorts.stderr ?? process.stderr).write('--live-local applies to Story runs, not standalone .prompt.md or app-map.json targets.\n');
    return 2;
  }
  if (opts['--live-local'] === true && words.length === 0 && typeof rawTryOverride !== 'function') {
    const root = repoTopRoot(cwd);
    if (root) {
      try {
        const found = findTests({ root, excludeFixtureProjects: true }, rawForwardPorts);
        if (!found.tests.length && !(found.untested?.length)) {
          const policy = found.workspace ?? loadRuntimeWorkspace({ root });
          const standalonePrompts = [...(found.discoveryVisible ?? found.visible ?? [])]
            .filter(path => path.endsWith('.prompt.md') && allowsRuntimePath(policy, path));
          if (standalonePrompts.length === 1) {
            (rawForwardPorts.stderr ?? process.stderr).write('--live-local applies to Story runs, not standalone .prompt.md or app-map.json targets.\n');
            return 2;
          }
        }
      } catch {}
    }
  }
  const tryQuiet = opts['--quiet'] === true || opts['-q'] === true;
  const tryStatePrep = prepareRuntimeStateEnv({
    env: rawForwardPorts.env ?? process.env,
    cwd,
    needsWrite: !(opts['--show-data'] === true),
    stderr: rawForwardPorts.stderr ?? process.stderr,
    quiet: tryQuiet,
  });
  if (tryStatePrep.error) {
    (rawForwardPorts.stderr ?? process.stderr).write(`${tryStatePrep.error.message}\n`);
    return tryStatePrep.error.exitCode;
  }
  const stateForwardPorts = tryStatePrep.fellBack ? { ...rawForwardPorts, env: tryStatePrep.env } : rawForwardPorts;
  const forwardPorts = await withLiveLocalPorts(normalizedInput, stateForwardPorts);
  const isDirectProgramTarget =
    words.length >= 1 &&
    typeof words[0] === 'string' &&
    (words[0].endsWith('.prompt.md') || basename(words[0]) === 'app-map.json');
  if (freshRequested) {
    const stderr = forwardPorts.stderr ?? process.stderr;
    if (opts['--fresh'] !== true) {
      stderr.write('--fresh takes no value.\n');
      return 2;
    }
    if (opts['--stop']) {
      stderr.write('pdd --stop takes only a STORY or PROMPT.md target. Run pdd --stop --help.\n');
      return 2;
    }
    if (opts['--save-last']) {
      stderr.write('Choose one of --cli (with optional --shell), --shell, --serve, --page, --save-last or --stop.\n');
      return 2;
    }
    if (!opts['--new'] && !isDirectProgramTarget) {
      const existing = findExistingTryForFresh(cwd, words, opts, forwardPorts.env ?? process.env, forwardPorts);
      if (existing) {
        const productArgs = [
          '--product',
          ...(existing.story ? [existing.story] : []),
          ...(typeof opts['--journey'] === 'string' && opts['--journey'] ? ['--journey', opts['--journey']] : []),
        ].join(' ');
        const targetCmd = existing.product
          ? `pdd ${productArgs} --fresh --new`
          : `pdd ${existing.story || '.'} --fresh --new`;
        stderr.write(
          `A Try for "${existing.title}" is already open. --fresh applies only to a new Try: run ${targetCmd} (it stops the open Try first).\n`,
        );
        return 2;
      }
    }
  }
  let runInput = normalizedInput;
  if (typeof rawTryOverride !== 'function' && isDirectProgramTarget) {
    const stderr = forwardPorts.stderr ?? process.stderr;
    if (opts['--stop']) {
      const stopDisallowed = [
        '--tab', '--new', '--fresh', '--live-local', '--command-manifest', '--allow-live-writes',
        '--no-open', '--no-wait', '--app-map', '--product',
        '--parts', '--journey', '--max-calls', '--cli', '--shell', '--serve',
        '--allow-origins', '--trust-proxy', '--serve-token', '--serve-header', '--page',
        '--save-last', '--agent', '--data', '--show-data', '--quiet', '-q',
      ];
      if (words.length > 1 || stopDisallowed.some(flag => opts[flag] !== undefined)) {
        stderr.write('pdd --stop takes only a STORY or PROMPT.md target. Run pdd --stop --help.\n');
        return 2;
      }
      const env = forwardPorts.env ?? process.env;
      const root = repoTopRoot(cwd);
      let realRoot = null;
      if (root) {
        try { realRoot = realpathSync(root); } catch {}
      }
      let realCwd = resolve(cwd);
      try { realCwd = realpathSync(cwd); } catch {}
      const stateDir = resolve(env?.PDD_STATE_DIR || join(env?.HOME || homedir(), '.pdd', 'runtime'));
      const relTarget = realRoot ? relative(realRoot, resolve(realCwd, words[0])).split(sep).join('/') : words[0].replace(/^\.\//, '');
      const matchingStoryTries = [];
      if (realRoot) {
        try {
          const repoKey = createHash('sha256').update(realRoot).digest('hex').slice(0, 16);
          const repoFile = join(stateDir, 'repos', `${repoKey}.json`);
          const st = initialLstatSync(repoFile);
          if (!st.isSymbolicLink() && st.isFile()) {
            const tries = JSON.parse(initialReadFileSync(repoFile, 'utf8'))?.tries;
            if (tries && typeof tries === 'object' && !Array.isArray(tries)) {
              for (const record of Object.values(tries)) {
                if (!record || typeof record !== 'object' || typeof record.id !== 'string' || !record.id) continue;
                const promptKeys = Object.keys(record.prompt_hashes ?? {});
                if (record.prompt === relTarget || record.entry === relTarget || promptKeys.includes(relTarget)) {
                  matchingStoryTries.push({ id: record.id, label: record.story || record.id });
                }
              }
            }
          }
        } catch {}
      }
      if (matchingStoryTries.length === 1) {
        runInput = { ...input, words: [matchingStoryTries[0].id], options: { '--stop': true } };
      } else if (matchingStoryTries.length > 1) {
        const labels = matchingStoryTries.map(item => item.label).join(', ');
        stderr.write(`Multiple open Try sessions use "${words[0]}" (${labels}). Stop one with pdd --stop <STORY|ID>.\n`);
        return 2;
      } else {
        let programSessionId = null;
        if (realRoot && relTarget && !relTarget.startsWith('../')) {
          const rootsToCheck = [...new Set([realRoot, root].filter(Boolean))];
          for (const candidateRoot of rootsToCheck) {
            const metaPath = join(stateDir, 'programs', `${createHash('sha256').update(`${candidateRoot}\0${relTarget}`).digest('hex')}.json`);
            try {
              const st = initialLstatSync(metaPath);
              if (!st.isSymbolicLink() && st.isFile()) {
                const parsed = JSON.parse(initialReadFileSync(metaPath, 'utf8'));
                if (typeof parsed?.id === 'string' && parsed.id) {
                  programSessionId = parsed.id;
                  break;
                }
              }
            } catch {}
          }
        }
        if (programSessionId) {
          runInput = { ...input, words: [relTarget], options: { '--stop': true } };
        } else {
          stderr.write(`No open Try for "${words[0]}".\n`);
          return 2;
        }
      }
    } else if (opts['--save-last']) {
      stderr.write('pdd --save-last takes an optional STORY, not a standalone prompt file. Run pdd --save-last --help.\n');
      return 2;
    } else if (opts['--product']) {
      stderr.write('pdd --product composes the repository product maps; omit standalone prompt files. Run pdd --product --help.\n');
      return 2;
    } else if ((opts['--cli'] || opts['--shell']) && basename(words[0]) === 'app-map.json') {
      stderr.write('Use --cli or --shell with a CLI prompt (.prompt.md) or Story, not app-map.json.\n');
      return 2;
    } else if (
      words[0].endsWith('.prompt.md') &&
      (words.length > 1 || ['--show-data', '-q', '--quiet'].some(key => opts[key] !== undefined))
    ) {
      const nextOpts = { ...opts };
      if (nextOpts['--no-open'] === true) delete nextOpts['--no-open'];
      for (const [key, value] of Object.entries(nextOpts)) {
        const valid = key === '--data'
          ? typeof value === 'string' && value.trim().length > 0
          : DIRECT_CLI_ALLOWED_OPTION_KEYS.has(key) && typeof value === 'boolean';
        if (!valid) {
          stderr.write(`pdd: Invalid direct program option: ${key}. Direct CLI runs accept --data FILE, --fresh, --show-data, -q/--quiet, and --no-open.\n`);
          stderr.write(`Fix: Remove ${key} when passing program arguments, or omit program arguments to open an interactive session with ${key}.\n`);
          return 2;
        }
      }
      if (nextOpts['--no-open'] !== opts['--no-open']) {
        runInput = { ...normalizedInput, options: nextOpts };
      }
    }
  }
  const [
    ,
    { loadAgentDefinitions },
    { parseProductDocuments, parseProductWorldWriters },
    { lineReader },
  ] = await Promise.all([
    import('./secret-redaction.mjs'),
    import('./agent-config.mjs'),
    import('./product-documents.mjs'),
    import('./shared/line-reader.mjs'),
  ]);
  // Zero-dependency compatibility stubs for bundled @promptdriven/runtime-client@1.1.1,
  // which checks ports.promptPath and ports.askApproval inside runTry's collectApprovals loop.
  const compatPromptPath = (_root, _cwd, word) => {
    if (typeof word !== 'string') return null;
    const cleaned = word.replace(/[\x00-\x1f\x7f-\x9f]/g, '').trim().replace(/\\/g, '/').replace(/^(?:\.\/)+/, '');
    if (!cleaned || !cleaned.endsWith('.prompt.md') || cleaned.startsWith('/') || /^[A-Za-z]:/.test(cleaned) || cleaned.split('/').includes('..')) return null;
    return cleaned;
  };
  const compatAskApproval = async ({ path } = {}) => {
    const target = typeof path === 'string' && path ? cleanText(path) : 'prompt';
    return {
      state: 'declined',
      message: `not approved: ${target} (approve prompt changes in chat or GitHub PR review).`,
    };
  };
  const defaultDiscoverAgents = async (...args) => (await import('./shared/agent-process.mjs')).discoverAgents(...args);
  const defaultAskAgent = async (turnInput, ...rest) => askAgent(turnInput, ...rest);
  const defaultAgentBridge = (context, test, tryId, opts, link) =>
    createAgentBridge(context, test, tryId, opts, link, {
      redaction: forwardPorts.redaction ?? seamRedaction(forwardPorts),
      redactSecrets: forwardPorts.redactSecrets,
      loadAgentDefinitions: forwardPorts.loadAgentDefinitions ?? forwardPorts.agents?.loadDefinitions ?? loadAgentDefinitions,
      discoverAgents: forwardPorts.discoverAgents ?? forwardPorts.agents?.list,
      runAgentProcess: forwardPorts.runAgentProcess ?? forwardPorts.agents?.run,
      askAgent: forwardPorts.askAgent ?? forwardPorts.agents?.ask,
      evidenceEligibility: forwardPorts.evidenceEligibility ?? forwardPorts.readEvidenceEligibility ?? lazyEvidenceEligibility,
      guidePorts: forwardPorts.guidePorts,
    });
  const invokeRunTry = typeof rawTryOverride === 'function' ? rawTryOverride : runtimeRunTry;
  const lazyOverlay = { cwd, ports: forwardPorts, map: undefined };
  const isDirectPromptRun = typeof rawTryOverride !== 'function' && words.length >= 1 && typeof words[0] === 'string' && words[0].endsWith('.prompt.md');
  const tryDoorMode = Boolean(opts['--cli'] || opts['--shell'] || opts['--serve'] !== undefined);
  const usesTryAuthProbe = typeof rawTryOverride !== 'function' && !opts['--stop'] && !opts['--save-last'] && !opts['--show-data'];
  const invoke = (tryInput, tryPorts) =>
    withScenarioOverlay(lazyOverlay, async () => {
      const rawStderr = tryPorts.stderr ?? process.stderr;
      const tryStderr = isDirectPromptRun
        ? wrapDirectProgramAdmittedFallbackStream(rawStderr, { cwd, promptArg: words[0], ports: tryPorts })
        : rawStderr;
      const boundPorts = seamRuntimePorts(
        withPortDefaults(withEligibilityDefault({ ...tryPorts, stderr: tryStderr }, lazyEvidenceEligibility), {
          tryLauncherUrl: TRY_LAUNCHER_URL,
          agentBridge: defaultAgentBridge,
          loadAgentDefinitions: tryPorts.loadAgentDefinitions ?? tryPorts.agents?.loadDefinitions ?? loadAgentDefinitions,
          discoverAgents: tryPorts.discoverAgents ?? tryPorts.agents?.list ?? defaultDiscoverAgents,
          askAgent: tryPorts.askAgent ?? tryPorts.agents?.ask ?? defaultAskAgent,
          parseProductDocuments,
          parseProductWorldWriters,
          askApproval: compatAskApproval,
          lineReader,
          promptPath: compatPromptPath,
          files: wrapCaseFilesForShortJson(tryPorts.files, tryPorts),
          redaction: seamRedaction(tryPorts),
        }),
        { cwd },
      );
      if (usesTryAuthProbe) {
        boundPorts.gh = wrapGhForLazyAuthStop(tryPorts, { cwd, env: boundPorts.env ?? tryPorts.env ?? process.env, doorMode: tryDoorMode });
      }
      try {
        return await invokeRunTry(tryInput, boundPorts);
      } catch (error) {
        if (error instanceof SeamAuthStop) {
          rawStderr.write(`${error.message}\n`);
          return error.exitCode;
        }
        if (!tryStatePrep.fellBack && isRuntimeStateMkdirError(error, tryStatePrep.defaultDir)) {
          const retryPrep = prepareRuntimeStateEnv({
            env: tryPorts.env ?? process.env,
            cwd,
            needsWrite: true,
            forceFallback: true,
            stderr: rawStderr,
            quiet: tryQuiet,
          });
          if (retryPrep.error) {
            rawStderr.write(`${retryPrep.error.message}\n`);
            return retryPrep.error.exitCode;
          }
          boundPorts.env = retryPrep.env;
          if (usesTryAuthProbe) {
            boundPorts.gh = wrapGhForLazyAuthStop(tryPorts, { cwd, env: retryPrep.env, doorMode: tryDoorMode });
          }
          try {
            return await invokeRunTry(tryInput, boundPorts);
          } catch (retryError) {
            if (retryError instanceof SeamAuthStop) {
              rawStderr.write(`${retryError.message}\n`);
              return retryError.exitCode;
            }
            throw retryError;
          }
        }
        throw error;
      }
    });

  const skipSeamAutoScreenTab = typeof rawTryOverride !== 'function' && runtimeClientSupportsPlainProseUi();
  const screenTabMode = skipSeamAutoScreenTab
    ? 'none'
    : classifyPlainProseScreenTab(runInput, cwd, forwardPorts, lazyOverlay);
  if (screenTabMode === 'reopen') {
    const baseStderr = forwardPorts.stderr ?? process.stderr;
    const reopenStderr = wrapFilteredStream(baseStderr, text => text.includes(FORM_TAB_NOTICE));
    return invoke(runInput, { ...forwardPorts, stderr: reopenStderr });
  }
  const effectiveInput =
    screenTabMode === 'inject'
      ? { ...runInput, options: { ...opts, '--tab': 'screen' } }
      : screenTabMode === 'inject-call'
        ? { ...runInput, options: { ...opts, '--tab': 'call' } }
        : runInput;
  if ((screenTabMode === 'inject' || screenTabMode === 'inject-call') && !opts['--new']) {
    let reopenAutoTabConflict = false;
    let startupSucceeded = false;
    const emittedBeforeFallback = new Set();
    const baseStdout = forwardPorts.stdout ?? process.stdout;
    const baseStderr = forwardPorts.stderr ?? process.stderr;
    const observedStdout = wrapFilteredStream(baseStdout, text => {
      if (!startupSucceeded && TRY_STARTUP_DONE_RE.test(text)) {
        startupSucceeded = true;
        emittedBeforeFallback.clear();
      }
      return false;
    });
    const filteredStderr = wrapFilteredStream(baseStderr, text => {
      if (!startupSucceeded) {
        if (REOPEN_TAB_CONFLICT_RE.test(text)) {
          reopenAutoTabConflict = true;
          return true;
        }
        if (TRY_STARTUP_DONE_RE.test(text)) {
          startupSucceeded = true;
          emittedBeforeFallback.clear();
        } else if (emittedBeforeFallback.size < REOPEN_FALLBACK_LINE_LIMIT && text.length <= DIRECT_PROMPT_STDERR_LIMIT) {
          emittedBeforeFallback.add(text);
        }
      }
      return false;
    });
    const code = await invoke(effectiveInput, { ...forwardPorts, stdout: observedStdout, stderr: filteredStderr });
    if (!startupSucceeded && code === 2 && reopenAutoTabConflict) {
      const reopenStderr = wrapFilteredStream(baseStderr, text => {
        if (emittedBeforeFallback.has(text)) {
          emittedBeforeFallback.delete(text);
          return true;
        }
        return text.includes(FORM_TAB_NOTICE);
      });
      return invoke(normalizedInput, { ...forwardPorts, stderr: reopenStderr });
    }
    return code;
  }
  return invoke(effectiveInput, forwardPorts);
}

export async function createAgentBridge(context, test, tryId, options, link, seamPorts = {}) {
  const [, { loadAgentDefinitions }, { discoverAgents, runAgentProcess }] = await Promise.all([
    import('./secret-redaction.mjs'),
    import('./agent-config.mjs'),
    import('./shared/agent-process.mjs'),
  ]);
  const boundRun = seamPorts.runAgentProcess ?? seamPorts.agents?.run ?? runAgentProcess;
  const defaultAsk = turnInput =>
    runtimeAskAgent({ ...turnInput, run: turnInput?.run ?? boundRun }, seamPorts);
  return runtimeCreateAgentBridge(
    context,
    test,
    tryId,
    options,
    link,
    seamRuntimePorts(
      withPortDefaults(withEligibilityDefault(seamPorts, lazyEvidenceEligibility), {
        loadAgentDefinitions:
          seamPorts.loadAgentDefinitions ?? seamPorts.agents?.loadDefinitions ?? loadAgentDefinitions,
        discoverAgents: seamPorts.discoverAgents ?? seamPorts.agents?.list ?? discoverAgents,
        runAgentProcess: boundRun,
        askAgent: seamPorts.askAgent ?? seamPorts.agents?.ask ?? defaultAsk,
        redaction: seamRedaction(seamPorts),
      }),
    ),
  );
}

export async function openCli(context, test, sessionId, options) {
  const nextContext =
    context && typeof context.ports === 'object' && context.ports !== null
      ? { ...context, ports: seamRuntimePorts(withPortDefaults(context.ports, { tryLauncherUrl: TRY_LAUNCHER_URL })) }
      : context;
  return runtimeOpenCli(nextContext, test, sessionId, options);
}

export async function openServe(context, test, sessionId, options) {
  const nextContext =
    context && typeof context.ports === 'object' && context.ports !== null
      ? { ...context, ports: seamRuntimePorts(context.ports) }
      : context;
  return runtimeOpenServe(nextContext, test, sessionId, options);
}

export async function runShim(descriptorPath, argv, ports = {}) {
  const [, { lineReader }] = await Promise.all([
    import('./secret-redaction.mjs'),
    import('./shared/line-reader.mjs'),
  ]);
  const shimPorts = seamRuntimePorts(
    withPortDefaults(ports, {
      lineReader,
      redaction: seamRedaction(ports),
      files: wrapCaseFilesForShortJson(ports.files, ports),
    }),
  );
  return runtimeRunShim(descriptorPath, argv, shimPorts);
}

export async function saveLast(input) {
  const { lineReader } = await import('./shared/line-reader.mjs');
  const nextInput =
    input && typeof input === 'object'
      ? {
          ...input,
          ports: seamRuntimePorts(seamCasePorts(withPortDefaults(input.ports ?? {}, { lineReader }))),
        }
      : input;
  return runtimeSaveLast(nextInput);
}

export async function runDoorCall(descriptor, input, ports = {}) {
  await import('./secret-redaction.mjs');
  const doorPorts = seamRuntimePorts(withPortDefaults(ports, { redaction: seamRedaction(ports) }));
  return runtimeRunDoorCall(descriptor, input, doorPorts);
}

export async function readTryOwner(input = {}, ports = {}) {
  const [, { parseProductDocuments, parseProductWorldWriters }] = await Promise.all([
    import('./secret-redaction.mjs'),
    import('./product-documents.mjs'),
  ]);
  const cwd = input?.cwd ?? process.cwd();
  const boundPorts = seamRuntimePorts(
    withPortDefaults(withEligibilityDefault(ports, lazyEvidenceEligibility), {
      tryLauncherUrl: TRY_LAUNCHER_URL,
      parseProductDocuments,
      parseProductWorldWriters,
      files: wrapCaseFilesForShortJson(ports.files, ports),
      redaction: seamRedaction(ports),
    }),
    { cwd },
  );
  return runWithScenarioOverlay(cwd, boundPorts, () => runtimeReadTryOwner(input, boundPorts));
}

export async function observeTryCall(input = {}, ports = {}) {
  await import('./secret-redaction.mjs');
  return runtimeObserveTryCall(
    input,
    seamSelectionPorts(withPortDefaults(ports, { redaction: seamRedaction(ports) })),
  );
}

export function projectCheckReconciliation(input, ports = {}) {
  const impl =
    typeof ports?.projectCheckReconciliation === 'function'
      ? ports.projectCheckReconciliation
      : rawProjectCheckReconciliation;
  return impl(input);
}

export async function reconcileCheckReceipt(input = {}, ports = {}) {
  const rawRequestId = input?.requestId;
  if (typeof rawRequestId !== 'string' || !UUID_RE.test(rawRequestId)) {
    throw Object.assign(
      new Error(`Invalid CHECK request UUID "${cleanText(safeRequestIdDisplay(rawRequestId))}". Pass the original external request UUID.`),
      { code: 'invalid-request-id', exitCode: 2 },
    );
  }
  const { reconcileCheckReceipt: injectedReconcile, ...forwardPorts } = ports ?? {};
  const impl = typeof injectedReconcile === 'function' ? injectedReconcile : rawReconcileCheckReceipt;
  await import('./secret-redaction.mjs');
  return impl(
    input,
    seamRuntimePorts(withPortDefaults(forwardPorts, { redaction: seamRedaction(forwardPorts) }), {
      cwd: input?.cwd ?? process.cwd(),
    }),
  );
}

export async function reconcileCheckBatch(input = {}, ports = {}) {
  const rawBatchId = input?.batchId;
  if (typeof rawBatchId !== 'string' || !BATCH_RE.test(rawBatchId)) {
    throw Object.assign(
      new Error(`Invalid local batch ID "${cleanText(safeRequestIdDisplay(rawBatchId))}". Pass a batch ID like 20261107-182617-8r61.`),
      { code: 'invalid-batch-id', exitCode: 2 },
    );
  }
  const { reconcileCheckBatch: injectedReconcile, ...forwardPorts } = ports ?? {};
  const impl = typeof injectedReconcile === 'function' ? injectedReconcile : rawReconcileCheckBatch;
  await import('./secret-redaction.mjs');
  return impl(
    input,
    seamRuntimePorts(withPortDefaults(forwardPorts, { redaction: seamRedaction(forwardPorts) }), {
      cwd: input?.cwd ?? process.cwd(),
    }),
  );
}

export async function reconcileStaleReservations(input = {}, ports = {}) {
  const { reconcileStaleReservations: injectedReconcile, ...forwardPorts } = ports ?? {};
  const impl = typeof injectedReconcile === 'function' ? injectedReconcile : rawReconcileStaleReservations;
  await import('./secret-redaction.mjs');
  return impl(
    input,
    seamRuntimePorts(withPortDefaults(forwardPorts, { redaction: seamRedaction(forwardPorts) }), {
      cwd: input?.cwd ?? process.cwd(),
    }),
  );
}

export async function runProgram(input = {}, ports = {}) {
  const [, { lineReader }] = await Promise.all([
    import('./secret-redaction.mjs'),
    import('./shared/line-reader.mjs'),
  ]);
  const cwd = input?.cwd ?? process.cwd();
  const statePrep = prepareRuntimeStateEnv({
    env: ports.env ?? process.env,
    cwd,
    needsWrite: true,
    stderr: ports.stderr ?? process.stderr,
    quiet: Boolean(input?.options?.['--quiet'] || input?.options?.['-q']),
  });
  if (statePrep.error) {
    (ports.stderr ?? process.stderr).write(`${statePrep.error.message}\n`);
    return statePrep.error.exitCode;
  }
  const effectivePorts = statePrep.fellBack ? { ...ports, env: statePrep.env } : ports;
  return runtimeRunProgram(
    input,
    seamRuntimePorts(
      withPortDefaults(effectivePorts, {
        lineReader,
        redaction: seamRedaction(effectivePorts),
        files: wrapCaseFilesForShortJson(effectivePorts.files, effectivePorts),
      }),
      { cwd },
    ),
  );
}

export async function run(input = {}, ports = {}) {
  return runProgram(input, ports);
}

export function createTryTools(input, ports = {}) {
  const lazyParseProductDocuments = (...args) => hostProductDocuments().parseProductDocuments(...args);
  const lazyParseProductWorldWriters = (...args) => hostProductDocuments().parseProductWorldWriters(...args);
  const cwd = input?.cwd ?? process.cwd();
  return runtimeCreateTryTools(
    input,
    seamRuntimePorts(
      withPortDefaults(withEligibilityDefault(ports, lazyEvidenceEligibility), {
        tryLauncherUrl: TRY_LAUNCHER_URL,
        parseProductDocuments: lazyParseProductDocuments,
        parseProductWorldWriters: lazyParseProductWorldWriters,
        saveDoorCase,
        applyPendingCaseWithHandoff,
        files: wrapCaseFilesForShortJson(ports.files, ports),
        redaction: seamRedaction(ports),
      }),
      { cwd, wrapStdout: false },
    ),
  );
}

export async function runMcp(input, ports = {}) {
  const [, { parseProductDocuments, parseProductWorldWriters }] = await Promise.all([
    import('./secret-redaction.mjs'),
    import('./product-documents.mjs'),
  ]);
  const cwd = input?.cwd ?? process.cwd();
  const statePrep = prepareRuntimeStateEnv({
    env: ports.env ?? process.env,
    cwd,
    needsWrite: true,
    stderr: ports.stderr ?? process.stderr,
    quiet: false,
  });
  if (statePrep.error) {
    (ports.stderr ?? process.stderr).write(`${statePrep.error.message}\n`);
    return statePrep.error.exitCode;
  }
  const effectivePorts = statePrep.fellBack ? { ...ports, env: statePrep.env } : ports;
  return runtimeRunMcp(
    input,
    seamRuntimePorts(
      withPortDefaults(withEligibilityDefault(effectivePorts, lazyEvidenceEligibility), {
        clientVersion: clientVersion(),
        tryLauncherUrl: TRY_LAUNCHER_URL,
        parseProductDocuments,
        parseProductWorldWriters,
        saveDoorCase,
        applyPendingCaseWithHandoff,
        files: wrapCaseFilesForShortJson(effectivePorts.files, effectivePorts),
        redaction: seamRedaction(effectivePorts),
      }),
      { cwd, wrapStdout: false },
    ),
  );
}

function createDefaultCaseFiles() {
  return {
    lstat: fs.lstatSync,
    read: initialReadFileSync,
    open: fs.openSync,
    write: fs.writeFileSync,
    close: fs.closeSync,
    sync: fs.fsyncSync,
    stat: fs.fstatSync,
    mkdir: fs.mkdirSync,
    list: fs.readdirSync,
    rename: fs.renameSync,
    unlink: fs.unlinkSync,
    link: fs.linkSync,
    realpath: realpathSync,
  };
}

function wrapCaseFilesForShortJson(baseFiles, ports = {}) {
  if (baseFiles?.__pddShortCaseFiles) return baseFiles;
  const rawFiles = baseFiles ?? createDefaultCaseFiles();
  const openReadPaths = new Map();

  const convertShortText = (filePath, rawResult, options) => {
    if (
      typeof filePath !== 'string' ||
      !filePath.endsWith('.json') ||
      filePath.includes(`${sep}node_modules${sep}`) ||
      filePath.includes(`${sep}.pdd${sep}`) ||
      filePath.endsWith('.received.json') ||
      filePath.endsWith('.transaction.json') ||
      filePath.endsWith('.meta.json') ||
      filePath.endsWith('.origin.json')
    ) {
      return rawResult;
    }
    const rawText = Buffer.isBuffer(rawResult) ? rawResult.toString('utf8') : String(rawResult);
    const compiler = hostScenarioCompiler();
    let parsed;
    try {
      parsed = compiler.parseExactScenarioJson(rawText);
    } catch {
      return rawResult;
    }
    if (!compiler.needsScenarioCompile(parsed)) return rawResult;
    const root = repoTopRoot(dirname(filePath));
    if (!root) return rawResult;
    let realRoot = root;
    let realFile = filePath;
    try {
      realRoot = rawFiles.realpath(root);
      realFile = rawFiles.realpath(filePath);
    } catch {}
    if (realFile !== realRoot && !realFile.startsWith(realRoot + sep)) return rawResult;
    const relPath = relative(realRoot, realFile).split(sep).join('/');
    const formatOut = outText => {
      if (typeof options === 'string') return Buffer.from(outText, 'utf8').toString(options);
      if (options && typeof options === 'object' && options.encoding) {
        return Buffer.from(outText, 'utf8').toString(options.encoding);
      }
      return Buffer.isBuffer(rawResult) ? Buffer.from(outText, 'utf8') : outText;
    };
    let storySource = null;
    let inferredStoryPath = typeof parsed.story_path === 'string' && parsed.story_path ? parsed.story_path : null;
    try {
      const found = findTests({ root: realRoot, excludeFixtureProjects: false }, ports);
      const matched = (found?.tests ?? []).find(t => t.path === relPath);
      if (matched && !matched.error && typeof matched.compiledText === 'string') {
        return formatOut(matched.compiledText);
      }
      if (matched?.storyPath && !inferredStoryPath) inferredStoryPath = matched.storyPath;
      if (typeof matched?.storySource === 'string') storySource = matched.storySource;
    } catch {}
    if (!storySource && inferredStoryPath) {
      try {
        const fullStory = rawFiles.realpath(join(realRoot, inferredStoryPath));
        if (fullStory === realRoot || fullStory.startsWith(realRoot + sep)) {
          storySource = initialReadFileSync(fullStory, 'utf8');
        }
      } catch {}
    }
    const compiled = compiler.compileScenarioText(rawText, {
      path: relPath,
      storyPath: inferredStoryPath,
      storySource,
    });
    if (compiled.refusal || !compiled.changed) return rawResult;
    return formatOut(compiled.text);
  };

  const wrapped = {
    ...rawFiles,
    open(filePath, flags, mode) {
      const fd = rawFiles.open(filePath, flags, mode);
      const writeMask =
        (fs.constants?.O_WRONLY ?? 1) |
        (fs.constants?.O_RDWR ?? 2) |
        (fs.constants?.O_CREAT ?? 0) |
        (fs.constants?.O_TRUNC ?? 0);
      if (typeof fd === 'number' && typeof filePath === 'string' && (Number(flags) & writeMask) === 0) {
        openReadPaths.set(fd, resolve(filePath));
      }
      return fd;
    },
    close(fd) {
      openReadPaths.delete(fd);
      return rawFiles.close(fd);
    },
    read(fdOrPath, options) {
      const rawResult = rawFiles.read(fdOrPath, options);
      const filePath =
        typeof fdOrPath === 'number'
          ? openReadPaths.get(fdOrPath)
          : typeof fdOrPath === 'string'
            ? resolve(fdOrPath)
            : null;
      return filePath ? convertShortText(filePath, rawResult, options) : rawResult;
    },
  };
  Object.defineProperty(wrapped, '__pddShortCaseFiles', { value: true });
  return wrapped;
}

function seamCasePorts(ports = {}) {
  const base = seamSelectionPorts(ports);
  return {
    ...base,
    files: wrapCaseFilesForShortJson(ports.files, ports),
  };
}

export async function migrateRuntimeWorkspace(input, ports = {}) {
  return runtimeMigrateWorkspace(input, seamCasePorts(withEligibilityDefault(ports, lazyEvidenceEligibility)));
}

export function runtimeWorkspaceMigrationStore(input, given = {}) {
  return rawRuntimeWorkspaceMigrationStore(input, seamCasePorts(given));
}

function normalizeSavedCaseCriteria(root, saved, options, ports) {
  if (
    options?.rawBytes !== undefined ||
    !saved ||
    typeof saved !== 'object' ||
    !saved.test ||
    typeof saved.test !== 'object' ||
    !Array.isArray(saved.test.criteria) ||
    !saved.test.criteria.some(c => typeof c?.id === 'string' && c.id.startsWith('ac-sha256-'))
  ) {
    return saved;
  }
  const targetPath = options?.seedTest?.path ?? saved.original_path;
  const storyPath = options?.seedTest?.storyPath ?? saved.story_path ?? saved.test.story_path;
  if (typeof root !== 'string' || typeof targetPath !== 'string') return saved;
  try {
    const found = findTests({ root, excludeFixtureProjects: false }, ports);
    const orig = (found?.tests ?? []).find(t => t.path === targetPath && (!storyPath || t.storyPath === storyPath));
    if (!Array.isArray(orig?.doc?.criteria) || !orig.doc.criteria.length) return saved;
    if (orig.doc.criteria.some(c => typeof c?.id === 'string' && c.id.startsWith('ac-sha256-'))) return saved;
    const localIdByText = new Map(
      orig.doc.criteria
        .filter(c => c && typeof c.id === 'string' && typeof c.text === 'string')
        .map(c => [c.text, c.id]),
    );
    const idMap = new Map();
    const mappedCriteria = saved.test.criteria.map(c => {
      if (!c || typeof c !== 'object' || typeof c.id !== 'string' || typeof c.text !== 'string') return c;
      const localId = localIdByText.get(c.text);
      if (!localId) return c;
      idMap.set(c.id, localId);
      return { ...c, id: localId };
    });
    if (!idMap.size) return saved;
    const mapId = id => (typeof id === 'string' && idMap.has(id) ? idMap.get(id) : id);
    const mappedSteps = Array.isArray(saved.test.steps)
      ? saved.test.steps.map(step =>
          !step || typeof step !== 'object'
            ? step
            : {
                ...step,
                ...(Array.isArray(step.checks)
                  ? {
                      checks: step.checks.map(chk =>
                        chk && typeof chk === 'object' && Object.hasOwn(chk, 'criterion_id')
                          ? { ...chk, criterion_id: mapId(chk.criterion_id) }
                          : chk,
                      ),
                    }
                  : {}),
                ...(Array.isArray(step.simulation_overrides)
                  ? {
                      simulation_overrides: step.simulation_overrides.map(ov =>
                        ov && typeof ov === 'object' && Object.hasOwn(ov, 'criterion_id')
                          ? { ...ov, criterion_id: mapId(ov.criterion_id) }
                          : ov,
                      ),
                    }
                  : {}),
              },
        )
      : saved.test.steps;
    return {
      ...saved,
      test: {
        ...saved.test,
        criteria: mappedCriteria,
        steps: mappedSteps,
      },
    };
  } catch {
    return saved;
  }
}

export function saveDoorCaseResult(root, saved, options = {}) {
  const basePorts = options?.ports ?? (options?.env ? { env: options.env } : {});
  const casePortsBound = seamCasePorts(basePorts);
  const normalizedSaved = normalizeSavedCaseCriteria(root, saved, options, casePortsBound);
  return rawSaveDoorCaseResult(root, normalizedSaved, { ...options, ports: casePortsBound });
}

export function saveDoorCase(root, saved, options = {}) {
  return saveDoorCaseResult(root, saved, options).message;
}

export async function acquireCaseWriteOwnership(input, ports = {}) {
  return rawAcquireCaseWriteOwnership(input, seamCasePorts(ports));
}

export async function applyPendingCase(input, ports = {}) {
  return rawApplyPendingCase(input, seamCasePorts(ports));
}

export async function applyPendingCaseWithHandoff(input, ports = {}) {
  return rawApplyPendingCaseWithHandoff(input, seamCasePorts(ports));
}

const SAVED_BATCH_RE = /^\d{8}-\d{6}-[a-z0-9]{4}$/;
const SAVED_BATCH_HEAD_BYTES = 2048;
const SAVED_BATCH_HEAD_CONCURRENCY = 32;
const SAVED_SHA256_RE = /^[a-f0-9]{64}$/;

function scanJsonStringEnd(text, start) {
  for (let i = start + 1; i < text.length; i++) {
    const ch = text.charCodeAt(i);
    if (ch === 92) {
      i++;
      if (i >= text.length) return -1;
      continue;
    }
    if (ch === 34) return i;
  }
  return -1;
}

function peekTopLevelBatchRoot(head, expectedBatchName) {
  let i = 0;
  const n = head.length;
  const skipWs = () => {
    while (i < n) {
      const ch = head.charCodeAt(i);
      if (ch === 32 || ch === 9 || ch === 10 || ch === 13) i++;
      else break;
    }
  };
  skipWs();
  if (i >= n || head.charCodeAt(i) !== 123) return null;
  i++;
  while (i < n) {
    skipWs();
    if (i >= n) return null;
    if (head.charCodeAt(i) === 125) return null;
    if (head.charCodeAt(i) !== 34) return null;
    const keyEnd = scanJsonStringEnd(head, i);
    if (keyEnd === -1) return null;
    let key;
    try { key = JSON.parse(head.slice(i, keyEnd + 1)); } catch { return null; }
    i = keyEnd + 1;
    skipWs();
    if (i >= n || head.charCodeAt(i) !== 58) return null;
    i++;
    skipWs();
    if (i >= n) return null;
    const ch = head.charCodeAt(i);
    if (ch === 34) {
      const valEnd = scanJsonStringEnd(head, i);
      if (valEnd === -1) return null;
      let val;
      try { val = JSON.parse(head.slice(i, valEnd + 1)); } catch { return null; }
      i = valEnd + 1;
      if (key === 'batch' && val !== expectedBatchName) return null;
      if (key === 'version') return null;
      if (key === 'root') return val;
    } else if (ch === 123 || ch === 91) {
      if (key === 'root' || key === 'batch' || key === 'version') return null;
      let depth = 1;
      i++;
      while (i < n && depth > 0) {
        const c = head.charCodeAt(i);
        if (c === 34) {
          const end = scanJsonStringEnd(head, i);
          if (end === -1) return null;
          i = end + 1;
        } else {
          if (c === 123 || c === 91) depth++;
          else if (c === 125 || c === 93) depth--;
          i++;
        }
      }
      if (depth !== 0) return null;
    } else {
      const valStart = i;
      while (i < n) {
        const c = head.charCodeAt(i);
        if (c === 44 || c === 125 || c === 32 || c === 9 || c === 10 || c === 13) break;
        i++;
      }
      if (i === valStart || i >= n) return null;
      const raw = head.slice(valStart, i);
      if (key === 'version' && raw !== '1') return null;
      if (key === 'root' || key === 'batch') return null;
    }
    skipWs();
    if (i >= n) return null;
    if (head.charCodeAt(i) === 44) { i++; continue; }
    if (head.charCodeAt(i) === 125) return null;
    return null;
  }
  return null;
}

const isPlainSavedObject = value => Boolean(value) && typeof value === 'object' && !Array.isArray(value);
const isSafeSavedRelative = path => typeof path === 'string' && path.length > 0 && !path.startsWith('/') && !path.includes('\\')
  && path.split('/').every(part => part && part !== '.' && part !== '..');
const isDiagnosticSavedBatch = batch => batch?.diagnostic_subset === true || batch?.rows?.some(row => row?.diagnostic_subset === true);
const isValidSavedStorySnapshot = (snapshot, story, tests) => isPlainSavedObject(snapshot)
  && snapshot.story_path === story
  && !(Array.isArray(snapshot.unavailable) && snapshot.unavailable.length > 0)
  && Array.isArray(snapshot.tests) && tests.every(test => snapshot.tests.includes(test))
  && Array.isArray(snapshot.files) && snapshot.files.length > 0
  && snapshot.files.every(file => isPlainSavedObject(file) && typeof file.path === 'string' && SAVED_SHA256_RE.test(file.sha256 ?? ''))
  && Array.isArray(snapshot.references)
  && snapshot.references.every(ref => isPlainSavedObject(ref) && typeof ref.kind === 'string' && typeof ref.target === 'string');

function resolveSavedBatchStory(batch, row) {
  if (row.story.endsWith('.md')) return row.story;
  if (isSafeSavedRelative(row.story_path) && row.story_path.endsWith('.md') && basename(row.story_path, '.md') === row.story) {
    return row.story_path;
  }
  const candidates = [...new Set((Array.isArray(batch.files) ? batch.files : []).filter(file => isSafeSavedRelative(file)
    && file.endsWith('.md') && basename(file, '.md') === row.story))];
  return candidates.length === 1 ? candidates[0] : null;
}

function hasCustomSavedEvidencePorts(ports) {
  return typeof ports?.readDir === 'function'
    || typeof ports?.readFile === 'function'
    || typeof ports?.captureSource === 'function';
}

function createFastDefaultSavedStoryEvidenceReader(ports = {}) {
  const env = ports.env ?? process.env;
  const canonical = ports.realpath ?? realpathSync;
  const realCache = new Map();
  const snapshotSets = new Map();
  const standardCaptureCache = new Map();

  const real = async targetPath => {
    if (realCache.has(targetPath)) return realCache.get(targetPath);
    let resolved;
    try { resolved = await canonical(targetPath); } catch { resolved = resolve(targetPath); }
    realCache.set(targetPath, resolved);
    return resolved;
  };

  const runStandardCapture = (folder, opts, capKey) => {
    if (standardCaptureCache.has(capKey)) {
      const cached = standardCaptureCache.get(capKey);
      if (cached.ok) return cached.value;
      throw cached.error;
    }
    try {
      const value = captureSource(folder, opts);
      standardCaptureCache.set(capKey, { ok: true, value });
      return value;
    } catch (error) {
      standardCaptureCache.set(capKey, { ok: false, error });
      throw error;
    }
  };

  const ensureSnapshotSet = (compareKey, folder, excludeFixtureProjects, allowMissingInterfaces, neededSeedTestsByStory) => {
    let state = snapshotSets.get(compareKey);
    if (!state) {
      state = {
        discovered: null,
        storiesByPath: new Map(),
        boundaryStories: new Set(),
        perStoryCache: new Map(),
        attemptedStories: new Set(),
      };
      snapshotSets.set(compareKey, state);
    }

    const pendingEntries = [...(neededSeedTestsByStory?.entries() ?? [])].filter(([story]) => !state.attemptedStories.has(story));
    if (pendingEntries.length > 0) {
      for (const [story] of pendingEntries) state.attemptedStories.add(story);
      const seedTests = [...new Set(pendingEntries.flatMap(([, list]) => list).filter(Boolean))].sort();
      if (seedTests.length > 0) {
        try {
          const capUnion = captureSource(folder, {
            tests: seedTests,
            appMap: null,
            ...(excludeFixtureProjects ? { excludeFixtureProjects: true } : {}),
            ...(allowMissingInterfaces ? { allowMissingInterfaces: true } : {}),
          });
          const plans = Array.isArray(capUnion?.bindingPlans) ? capUnion.bindingPlans : [];
          const scopedPlans = plans.filter(plan => plan?.boundary !== null);
          const allScoped = scopedPlans.length > 0 && scopedPlans.length === plans.length;
          const boundaryStorySet = new Set(scopedPlans.map(plan => plan?.story).filter(Boolean));
          for (const boundaryStory of boundaryStorySet) state.boundaryStories.add(boundaryStory);
          if (!allScoped && Array.isArray(capUnion?.stories)) {
            for (const entry of capUnion.stories) {
              if (typeof entry?.story_path === 'string' && !boundaryStorySet.has(entry.story_path)) {
                state.storiesByPath.set(entry.story_path, entry);
              }
            }
          }
        } catch {
          // Fall back cleanly to per-Story or standard capture when any Story fails preflight.
        }
      }
    }
    return state;
  };

  const ensureDiscovered = (state, folder, excludeFixtureProjects) => {
    if (state.discovered) return state.discovered;
    const found = findTests({ root: folder, ...(excludeFixtureProjects ? { excludeFixtureProjects: true } : {}) });
    const visibleSet = found?.visible instanceof Set ? found.visible : new Set();
    const testsByStory = new Map();
    for (const item of Array.isArray(found?.tests) ? found.tests : []) {
      const storyPath = item?.storyPath ?? item?.doc?.story_path;
      if (typeof storyPath !== 'string' || !storyPath) continue;
      let set = testsByStory.get(storyPath);
      if (!set) { set = new Set(); testsByStory.set(storyPath, set); }
      for (const testPath of Array.isArray(item.files) ? item.files : [item.path]) {
        if (typeof testPath === 'string' && testPath) set.add(testPath);
      }
    }
    state.discovered = { visibleSet, testsByStory };
    return state.discovered;
  };

  return async ({ root, comparisonRoot = root, withTests = false, anyRoot = false, limit = null } = {}) => {
    const directory = join(resolve(env.PDD_STATE_DIR || join(env.HOME || homedir(), '.pdd', 'runtime')), 'batches');
    let names;
    try {
      names = await fs.promises.readdir(directory);
    } catch (error) {
      if (error?.code === 'ENOENT') return { stories: [], warnings: [] };
      return rawCreateSavedStoryEvidenceReader(seamSelectionPorts(ports))({ root, comparisonRoot, withTests, anyRoot, limit });
    }
    const all = names.filter(name => typeof name === 'string' && SAVED_BATCH_RE.test(name)).sort();
    const windowed = Number.isSafeInteger(limit) && limit > 0 ? all.slice(-limit) : all;
    if (!windowed.length) return { stories: [], warnings: [] };

    const wanted = anyRoot ? null : await real(root);
    const keepFlags = Array.from({ length: windowed.length }, () => true);

    if (!anyRoot) {
      let cursor = 0;
      const concurrency = Math.min(SAVED_BATCH_HEAD_CONCURRENCY, windowed.length);
      await Promise.all(Array.from({ length: concurrency }, async () => {
        const buf = Buffer.allocUnsafe(SAVED_BATCH_HEAD_BYTES);
        while (cursor < windowed.length) {
          const idx = cursor++;
          const batchPath = join(directory, windowed[idx], 'batch.json');
          let fh;
          try {
            fh = await fs.promises.open(batchPath, 'r');
            const { bytesRead } = await fh.read(buf, 0, SAVED_BATCH_HEAD_BYTES, 0);
            const head = buf.subarray(0, bytesRead).toString('utf8');
            const peekedRoot = peekTopLevelBatchRoot(head, windowed[idx]);
            if (typeof peekedRoot === 'string' && await real(peekedRoot) !== wanted) {
              keepFlags[idx] = false;
            }
          } catch {
            // Keep unreadable or malformed entries so the raw reader reports exact warnings.
          } finally {
            if (fh) await fh.close();
          }
        }
      }));
    }

    const selectedNames = [];
    const batchTextByPath = new Map();
    const snapshotOnlyKeys = new Map();
    const wholeBatchKeys = new Set();
    const neededStoriesByCompareKey = new Map();
    const compareFolder = comparisonRoot === null ? null : await real(comparisonRoot);

    for (let i = 0; i < windowed.length; i++) {
      if (!keepFlags[i]) continue;
      const name = windowed[i];
      const batchPath = join(directory, name, 'batch.json');
      let text;
      try {
        text = await fs.promises.readFile(batchPath, 'utf8');
        batchTextByPath.set(batchPath, text);
      } catch {
        selectedNames.push(name);
        continue;
      }
      let batch;
      try {
        batch = JSON.parse(text);
        if (!isPlainSavedObject(batch) || batch.version !== 1 || batch.batch !== name
          || typeof batch.root !== 'string' || !Array.isArray(batch.rows)) {
          throw Error('invalid batch');
        }
      } catch {
        selectedNames.push(name);
        continue;
      }
      if (isDiagnosticSavedBatch(batch)) continue;
      if (!anyRoot && await real(batch.root) !== wanted) continue;
      const legacy = !Object.hasOwn(batch, 'intent');
      if (batch.intent !== 'check' && !legacy) continue;

      const rowsValid = batch.rows.every(row => isPlainSavedObject(row)
        && isSafeSavedRelative(row.test) && isSafeSavedRelative(row.story) && Array.isArray(row.request_ids));
      const resolvedStories = rowsValid ? batch.rows.map(row => resolveSavedBatchStory(batch, row)) : null;
      const allStoriesResolved = Boolean(resolvedStories && resolvedStories.every(s => s !== null));

      if (!withTests && !legacy && allStoriesResolved && batch.rows.every(row => row.request_ids.length === 0)) {
        continue;
      }

      selectedNames.push(name);

      if (compareFolder !== null && allStoriesResolved && SAVED_SHA256_RE.test(batch.source_sha256 ?? '')) {
        const excludeFixtureProjects = batch.exclude_fixture_projects === true;
        const allowMissingInterfaces = batch.lazy_interfaces === true;
        const compareKey = JSON.stringify([compareFolder, excludeFixtureProjects, allowMissingInterfaces]);
        const selectedByStory = new Map();
        for (let r = 0; r < batch.rows.length; r++) {
          const story = resolvedStories[r];
          if (!selectedByStory.has(story)) selectedByStory.set(story, new Set());
          selectedByStory.get(story).add(batch.rows[r].test);
        }
        const snapshots = Array.isArray(batch.contract_snapshots) ? batch.contract_snapshots : [];
        let needsWholeBatch = false;
        for (const [story, testSet] of selectedByStory) {
          const storyTests = [...testSet].sort();
          if (snapshots.some(item => isValidSavedStorySnapshot(item, story, storyTests))) {
            const capKey = JSON.stringify([compareFolder, storyTests, excludeFixtureProjects, allowMissingInterfaces]);
            if (!wholeBatchKeys.has(capKey)) {
              const prev = snapshotOnlyKeys.get(capKey);
              if (prev && prev.story !== story) {
                snapshotOnlyKeys.delete(capKey);
                wholeBatchKeys.add(capKey);
              } else {
                snapshotOnlyKeys.set(capKey, { story, compareKey, excludeFixtureProjects, allowMissingInterfaces });
                if (!neededStoriesByCompareKey.has(compareKey)) neededStoriesByCompareKey.set(compareKey, new Map());
                // Overwrite so the newest batch supplies the seed test list for each Story.
                if (storyTests.length) neededStoriesByCompareKey.get(compareKey).set(story, storyTests);
              }
            }
          } else {
            needsWholeBatch = true;
          }
        }
        if (needsWholeBatch) {
          const allBatchTests = [...new Set(batch.rows.map(row => row.test))].sort();
          const batchCapKey = JSON.stringify([compareFolder, allBatchTests, excludeFixtureProjects, allowMissingInterfaces]);
          wholeBatchKeys.add(batchCapKey);
          snapshotOnlyKeys.delete(batchCapKey);
        }
      }
    }

    if (!selectedNames.length) return { stories: [], warnings: [] };

    const fastCapture = (folder, opts = {}) => {
      const excludeFixtureProjects = opts.excludeFixtureProjects === true;
      const allowMissingInterfaces = opts.allowMissingInterfaces === true;
      const tests = Array.isArray(opts.tests) ? opts.tests : [];
      const compareKey = JSON.stringify([folder, excludeFixtureProjects, allowMissingInterfaces]);
      const capKey = JSON.stringify([folder, tests, excludeFixtureProjects, allowMissingInterfaces]);

      if (snapshotOnlyKeys.has(capKey) && !wholeBatchKeys.has(capKey)) {
        const { story } = snapshotOnlyKeys.get(capKey);
        const state = ensureSnapshotSet(
          compareKey,
          folder,
          excludeFixtureProjects,
          allowMissingInterfaces,
          neededStoriesByCompareKey.get(compareKey),
        );
        if (state.boundaryStories.has(story)) {
          return runStandardCapture(folder, opts, capKey);
        }
        const live = state.storiesByPath.get(story);
        if (live && Array.isArray(live.tests) && tests.every(testPath => live.tests.includes(testPath))) {
          return { sha256: null, stories: [live] };
        }
        const { visibleSet, testsByStory } = ensureDiscovered(state, folder, excludeFixtureProjects);
        const storySiblings = testsByStory.get(story);
        if (storySiblings && tests.length > 0 && tests.every(testPath => storySiblings.has(testPath) && visibleSet.has(testPath))) {
          const allSiblingsSelected = tests.length === storySiblings.size;
          if (!state.perStoryCache.has(story)) {
            try {
              const single = captureSource(folder, {
                tests: [...storySiblings].sort(),
                appMap: null,
                ...(excludeFixtureProjects ? { excludeFixtureProjects: true } : {}),
                ...(allowMissingInterfaces ? { allowMissingInterfaces: true } : {}),
              });
              const hasBoundary = Array.isArray(single?.bindingPlans)
                && single.bindingPlans.some(plan => plan?.boundary !== null);
              if (hasBoundary) state.boundaryStories.add(story);
              const value = { sha256: null, stories: Array.isArray(single?.stories) ? single.stories : null };
              state.perStoryCache.set(story, { ok: true, hasBoundary, value });
            } catch (error) {
              state.perStoryCache.set(story, { ok: false, error });
            }
          }
          const cached = state.perStoryCache.get(story);
          if (cached.ok) {
            if (!cached.hasBoundary || allSiblingsSelected) return cached.value;
          } else if (allSiblingsSelected) {
            throw cached.error;
          }
        }
      }

      return runStandardCapture(folder, opts, capKey);
    };

    const rawReader = rawCreateSavedStoryEvidenceReader(seamSelectionPorts({
      ...ports,
      env,
      realpath: real,
      readDir: () => selectedNames,
      readFile: filePath => (batchTextByPath.has(filePath) ? batchTextByPath.get(filePath) : initialReadFileSync(filePath, 'utf8')),
      captureSource: fastCapture,
    }));
    return rawReader({ root, comparisonRoot, withTests, anyRoot, limit: null });
  };
}

export function createSavedStoryEvidenceReader(ports = {}) {
  if (hasCustomSavedEvidencePorts(ports)) {
    return rawCreateSavedStoryEvidenceReader(seamSelectionPorts(ports));
  }
  return createFastDefaultSavedStoryEvidenceReader(ports);
}

export async function resendableStoryChecks(input, ports = {}) {
  return rawResendableStoryChecks(input, seamSelectionPorts(ports));
}

export async function savedStoryEvidence(input, ports = {}) {
  if (hasCustomSavedEvidencePorts(ports)) {
    return rawSavedStoryEvidence(input, seamSelectionPorts(ports));
  }
  return createFastDefaultSavedStoryEvidenceReader(ports)(input);
}

function commandWords(input = {}) {
  if (Array.isArray(input?.words)) return [...input.words];
  if (Array.isArray(input?.tests)) {
    return input.tests
      .map(item => (typeof item === 'string' ? item : item?.path ?? item?.story))
      .filter(item => typeof item === 'string' && item.length > 0);
  }
  return [];
}

function buildCheckInput(input = {}, { defaultCache = false, extraOptions = {} } = {}) {
  const cwd = input?.cwd ?? input?.root;
  const options = { ...(input?.options ?? {}), ...extraOptions };
  return {
    ...(cwd !== undefined ? { cwd } : {}),
    words: commandWords(input),
    options,
    cache: input?.cache ?? defaultCache,
    ...(input?.client !== undefined ? { client: input.client } : {}),
    ...(input?.workflow !== undefined ? { workflow: input.workflow } : {}),
  };
}

const LOCAL_WHAT_FLAGS = Object.freeze({
  files: '--files',
  'explain-bindings': '--explain-bindings',
});

const SIMULATE_MODES = new Set(['open', 'cli', 'serve', 'save-last', 'stop']);

export async function check(input = {}, ports = {}) {
  const extraOptions = {
    ...(input?.affected === true && input?.options?.['--affected'] === undefined ? { '--affected': true } : {}),
    ...(input?.fresh === true && input?.options?.['--fresh'] === undefined ? { '--fresh': true } : {}),
    ...(input?.liveLocal === true && input?.options?.['--live-local'] === undefined ? { '--live-local': true } : {}),
    ...(input?.commandManifest !== undefined && input?.options?.['--command-manifest'] === undefined ? { '--command-manifest': input.commandManifest } : {}),
    ...(input?.allowLiveWrites === true && input?.options?.['--allow-live-writes'] === undefined ? { '--allow-live-writes': true } : {}),
  };
  return runCheck(buildCheckInput(input, { defaultCache: true, extraOptions }), ports);
}

export async function lint(input = {}, ports = {}) {
  const extraOptions = {
    '--lint': true,
    ...(input?.local === true && input?.options?.['--local'] === undefined ? { '--local': true } : {}),
    ...(input?.emitV1 === true && input?.options?.['--emit-v1'] === undefined ? { '--emit-v1': true } : {}),
    ...(input?.write === true && input?.options?.['--write'] === undefined ? { '--write': true } : {}),
    ...(input?.bindCriteria === true && input?.options?.['--bind-criteria'] === undefined ? { '--bind-criteria': true } : {}),
  };
  return runCheck(buildCheckInput(input, { defaultCache: true, extraOptions }), ports);
}

export async function read(input = {}, ports = {}) {
  const cwd = input?.cwd ?? input?.root;
  const target = input?.call_id ?? input?.batch;
  const words = Array.isArray(input?.words)
    ? [...input.words]
    : target !== undefined && target !== null && target !== ''
      ? [String(target)]
      : [];
  return runCheck(
    {
      ...(cwd !== undefined ? { cwd } : {}),
      words,
      options: {
        ...(input?.options ?? {}),
        ...(input?.details === true && input?.options?.['--details'] === undefined ? { '--details': true } : {}),
        '--read': true,
      },
      cache: input?.cache ?? false,
      ...(input?.client !== undefined ? { client: input.client } : {}),
      ...(input?.workflow !== undefined ? { workflow: input.workflow } : {}),
    },
    ports,
  );
}

export async function retry(input = {}, ports = {}) {
  const cwd = input?.cwd ?? input?.root;
  const words = Array.isArray(input?.words) ? [...input.words] : [];
  const retryTarget = input?.batch ?? input?.options?.['--retry'];
  return runCheck(
    {
      ...(cwd !== undefined ? { cwd } : {}),
      words,
      options: {
        ...(input?.options ?? {}),
        ...(retryTarget !== undefined ? { '--retry': retryTarget } : {}),
      },
      cache: input?.cache ?? false,
      ...(input?.client !== undefined ? { client: input.client } : {}),
      ...(input?.workflow !== undefined ? { workflow: input.workflow } : {}),
    },
    ports,
  );
}

export async function local(input = {}, ports = {}) {
  const flag = LOCAL_WHAT_FLAGS[input?.what];
  if (!flag) {
    throw new RangeError(`Unsupported local inspection mode: ${String(input?.what)}`);
  }
  const extraOptions = { [flag]: true };
  return runCheck({ ...buildCheckInput(input, { defaultCache: false, extraOptions }), cache: false }, ports);
}

export async function simulate(input = {}, ports = {}) {
  if (input?.mode !== undefined && !SIMULATE_MODES.has(input.mode)) {
    throw new RangeError(`Unsupported simulate mode: ${String(input.mode)}`);
  }
  const cwd = input?.cwd ?? input?.root;
  const options = { ...(input?.options ?? {}) };
  if (input?.fresh === true && options['--fresh'] === undefined) options['--fresh'] = true;
  if (input?.liveLocal === true && options['--live-local'] === undefined) options['--live-local'] = true;
  if (input?.commandManifest !== undefined && options['--command-manifest'] === undefined) options['--command-manifest'] = input.commandManifest;
  if (input?.allowLiveWrites === true && options['--allow-live-writes'] === undefined) options['--allow-live-writes'] = true;
  if (input?.mode === 'cli') options['--cli'] = true;
  else if (input?.mode === 'serve' && options['--serve'] === undefined) options['--serve'] = input?.port ?? true;
  else if (input?.mode === 'save-last') options['--save-last'] = true;
  else if (input?.mode === 'stop') options['--stop'] = true;
  if (input?.allowOrigins !== undefined && options['--allow-origins'] === undefined) {
    options['--allow-origins'] = Array.isArray(input.allowOrigins) ? input.allowOrigins.join(',') : input.allowOrigins;
  }
  if (input?.trustProxy === true && options['--trust-proxy'] === undefined) options['--trust-proxy'] = true;
  if (input?.serveToken !== undefined && options['--serve-token'] === undefined) options['--serve-token'] = input.serveToken;
  if (input?.serveHeader !== undefined && options['--serve-header'] === undefined) options['--serve-header'] = input.serveHeader;
  const testWord =
    typeof input?.test === 'string' && input.test.length > 0
      ? input.test
      : input?.test && typeof input.test === 'object' && typeof (input.test.path ?? input.test.story) === 'string'
        ? input.test.path ?? input.test.story
        : typeof input?.prompt === 'string' && input.prompt.length > 0
          ? input.prompt
          : null;
  const words = Array.isArray(input?.words)
    ? [...input.words]
    : testWord !== null
      ? [testWord]
      : commandWords(input);
  return runTry({ ...(cwd !== undefined ? { cwd } : {}), words, options }, ports);
}

export async function jobs(input = {}, ports = {}) {
  const env = input?.env ?? ports?.env;
  return runJobs({ ...(input ?? {}), ...(env !== undefined ? { env } : {}) }, ports);
}

export async function health(input = {}, ports = {}) {
  const env = input?.env ?? ports?.env;
  return checkRuntimeHealth({ ...(input ?? {}), ...(env !== undefined ? { env } : {}) }, ports);
}

export async function mcp(input = {}, ports = {}) {
  const cwd = input?.cwd ?? input?.root;
  const words = Array.isArray(input?.words) ? [...input.words] : input?.story ? [input.story] : [];
  const env = input?.env ?? ports?.env;
  return runMcp(
    {
      ...(cwd !== undefined ? { cwd } : {}),
      words,
      ...(env !== undefined ? { env } : {}),
    },
    ports,
  );
}

export function contracts(input = {}, ports = {}) {
  const cwd = input?.cwd ?? input?.root;
  const words = Array.isArray(input?.words) ? [...input.words] : input?.sync ? ['sync'] : [];
  const options =
    input?.options !== undefined
      ? {
          ...input.options,
          ...(input?.write !== undefined && input.options['--write'] === undefined ? { '--write': input.write } : {}),
        }
      : input?.write !== undefined
        ? { '--write': input.write }
        : {};
  return runContracts({ ...(cwd !== undefined ? { cwd } : {}), words, options }, ports);
}

export const source = Object.freeze({
  identity({ root, tests, ...options } = {}, ports = {}) {
    const normalizedTests = Array.isArray(tests)
      ? tests
          .map(item => (typeof item === 'string' ? item : item?.path ?? item?.story))
          .filter(item => typeof item === 'string')
      : tests;
    return captureSource(
      root,
      { ...(normalizedTests !== undefined ? { tests: normalizedTests } : {}), ...options },
      ports,
    );
  },
});

export const saved = Object.freeze({
  results(input = {}, ports = {}) {
    return savedStoryEvidence(input, ports);
  },
});

export function render(result, { as = 'table' } = {}, ports = {}) {
  if (as === 'table') return renderText(result, ports);
  if (as === 'json') return renderJson(result, ports);
  if (as === 'story-lines') return storyLines(Array.isArray(result) ? result : result?.rows ?? [], ports);
  if (as === 'summary') {
    return summaryLine(
      Array.isArray(result) ? result : result?.rows ?? [],
      Array.isArray(result) ? null : result?.story ?? null,
      ports,
    );
  }
  throw new RangeError(`Unsupported render format: ${String(as)}`);
}

export {
  CHECK_STATES,
  DRAFT_SERVER_TEXT,
  LIMITS,
  OPEN_STATES,
  PROVIDER_TEXT,
  PreflightError,
  STALE_HINT,
  TEST_SCHEMA,
  acquireRuntimeBatchLock,
  allowsRuntimePath,
  baselineReport,
  buildAgentInput,
  buildClauseTable,
  causeText,
  checkInput,
  checkPlanResultLines,
  checkPlanResults,
  cleanText,
  compileLocalManifest,
  coverageText,
  defaultLineReader,
  defaultMaxCalls,
  discoveryRefusal,
  discoveryVisibleFiles,
  estimateCheckCalls,
  evaluateCheckBudget,
  exactIntegerLeaves,
  exactNumberSpelling,
  exactValue,
  executableInterfaceText,
  executeLocalCommand,
  extractPromptClauses,
  failedCheckCount,
  format,
  formatSize,
  formatWarningLines,
  gitFiles,
  hasProgress,
  hasPromptInterface,
  indexClauseTable,
  interfaceBlocks,
  interfaceFormatWarnings,
  interfaceKindProblems,
  interfaceSchemaProblems,
  isSecretPath,
  jsonRow,
  jsonSafe,
  loadRuntimeWorkspace,
  numberWarnings,
  otherFiles,
  outcomeDone,
  outcomeFor,
  outcomeOverall,
  outcomeText,
  parsePromptFrontmatter,
  parseScenarioJson,
  planProgramCase,
  planProgramSession,
  prepareProgramInvocation,
  providerText,
  productTapCallBound,
  progressText,
  progressTicker,
  projectAnswer,
  promptMarkdownTargets,
  promptRefusal,
  promptSchemaRefusals,
  proseSha256,
  readPrompt,
  refusalView,
  requireRuntimePath,
  resultOutcome,
  resultOverall,
  roundedNumberTokens,
  runtimeAgentPacketSlice,
  runtimeCheckPlanSlice,
  runtimeOrigin,
  runtimePromptClausesSlice,
  runtimeScenarioJsonSlice,
  runtimeWorkspaceSlice,
  scenarioShapeRefusal,
  schemaKeywordWarningLines,
  selectCheckTests,
  sha256,
  sinceText,
  sourceFilePort,
  staleHint,
  stepTimeLimit,
  stringifyScenarioJson,
  tarFiles,
  tryUsage,
  tryUsageHeaders,
  tryUsageLine,
  validLink,
  validateLocalManifest,
  validateLocalRequest,
  validateStepClauses,
  version,
  withExactIntegers,
  workspace,
};
