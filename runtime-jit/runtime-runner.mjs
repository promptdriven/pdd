// Prompt: prompts/cli/runtime-seam.prompt.md

import { createHash, randomBytes, randomUUID } from 'node:crypto';
import childProcess, { spawn, spawnSync } from 'node:child_process';
import fs, {
  accessSync, chmodSync, closeSync, constants as fsConstants, existsSync, fstatSync, lstatSync, mkdirSync, mkdtempSync,
  openSync, readFileSync, readSync, readlinkSync, realpathSync, renameSync, rmSync, statSync,
  unlinkSync, writeFileSync,
} from 'node:fs';
import { createRequire, syncBuiltinESMExports } from 'node:module';
import { createConnection } from 'node:net';
import { homedir, tmpdir } from 'node:os';
import { basename, dirname, isAbsolute, join, parse as parsePath, posix, relative, resolve, sep } from 'node:path';
import { createInterface } from 'node:readline/promises';
import { Transform } from 'node:stream';
import { StringDecoder } from 'node:string_decoder';
import { fileURLToPath, pathToFileURL } from 'node:url';

const HERE = dirname(fileURLToPath(import.meta.url));
const TRY_DOORS_URL = pathToFileURL(join(HERE, 'try-doors.mjs')).href;
import {
  billingOpenUrl,
  buildHostedEmbedOpenUrl,
  detectRepoSlug,
  finishTryExit,
  isRepoMetadataOptedOut,
  openerCommand,
  storyLabel,
  watchTryClosedFromWebsite,
  withJobContextHeaders,
} from './hosted-context.mjs';
import { createHostExecuteReal } from './execute-real.mjs';
import { redactHostedString, runHeadlessCall } from './headless-call.mjs';
import { prepareManagedServeRun } from './managed-serve.mjs';
import { maybeServePlainUiTry } from './plain-ui-serve.mjs';
import {
  RuntimeScopeError,
  allowsUploadPath,
  assertCaptureAllowed,
  checkRegularNoSymlink,
  installIgnoredBindingsOverlay,
  installRuntimeScopeOverlay,
  loadPhysicalWorkspaceAllowedPaths,
  loadRuntimeUploadPolicy,
  withRuntimeScopeFetchGuard,
} from './runtime-scope.mjs';
const RUNNER_PATH = fileURLToPath(import.meta.url);
const LOCK_STALE_MS = 10 * 60 * 1000;
const REAL_CODE_HANDOFF_SCHEMA_VERSION = 'pdd.real-code-handoff.v1';
const REAL_CODE_KINDS = new Set(['door', 'cli', 'http', 'mcp']);
const INDIRECT_LAUNCHERS = new Set(['cargo', 'go', 'npm', 'gradle', 'gradlew']);
const SHELL_LAUNCHERS = new Set(['sh', 'bash', 'zsh', 'dash', 'ksh']);
const FORBIDDEN_HANDOFF_KEYS = new Set(['__proto__', 'constructor', 'prototype']);
const HANDOFF_DB_IDENT_RE = /^[A-Za-z_][A-Za-z0-9_-]{0,63}$/;
const HANDOFF_ERROR_CODE_RE = /^[A-Za-z0-9._-]{1,128}$/;
const HANDOFF_RFC3339_UTC_RE = /^(\d{4})-(\d{2})-(\d{2})T(\d{2}):(\d{2}):(\d{2})(?:\.(\d{1,9}))?Z$/;
const HANDOFF_COMMIT_RE = /^(?:[0-9a-f]{40}|[0-9a-f]{64}|dirty:[0-9a-f]{32})$/;

const NON_INTERACTIVE_ENV_VARS = [
  'CI',
  'CODEX_THREAD_ID',
  'CLAUDECODE',
  'ANTIGRAVITY_AGENT',
  'GEMINI_CLI_SESSION',
  'GEMINI_CLI_SESSION_ID',
  'PDD_NO_OPEN',
  'PDD_NONINTERACTIVE',
];
const FALSY_ENV_VALUES = new Set(['', '0', 'false', 'no', 'off']);

function isTruthyEnvValue(value) {
  return !FALSY_ENV_VALUES.has(String(value ?? '').trim().toLowerCase());
}

function isCiEnv(env) {
  return isTruthyEnvValue(env?.CI);
}

export function hasNonInteractiveEnv(env) {
  if (!env || typeof env !== 'object') return false;
  if (NON_INTERACTIVE_ENV_VARS.some((key) => isTruthyEnvValue(env[key]))) return true;
  return Object.keys(env).some((key) => key.toUpperCase().startsWith('GEMINI_CLI_SESSION') && isTruthyEnvValue(env[key]));
}

export function hasExplicitInteractiveOption(options) {
  return Boolean(
    options
    && typeof options === 'object'
    && (options['--interactive'] === true || options['--wait'] === true || options['--shell'] === true),
  );
}

function isDirectCliPromptTarget(words, options) {
  const list = Array.isArray(words) ? words : [];
  const opts = options && typeof options === 'object' ? options : {};
  const firstPrompt = typeof list[0] === 'string' && list[0].endsWith('.prompt.md');
  if (!firstPrompt) return false;
  if (list.length > 1 || opts['--show-data'] === true || opts['--quiet'] === true || opts['-q'] === true) {
    return true;
  }
  return list.length === 1
    && !opts['--page']
    && !opts['--cli']
    && !opts['--shell']
    && opts['--serve'] === undefined
    && !opts['--product']
    && opts['--tab'] === undefined;
}

export function shouldAutoForwardNoWait(words, options, env) {
  const opts = options && typeof options === 'object' ? options : {};
  if (!hasNonInteractiveEnv(env) || hasExplicitInteractiveOption(opts)) return false;
  if (opts['--no-wait'] !== undefined) return false;
  if (
    opts['--stop']
    || opts['--save-last']
    || opts['--live-local']
    || opts['--host-mode'] !== undefined
    || opts['--surfaces'] !== undefined
    || opts['--agent'] !== undefined
  ) {
    return false;
  }
  return !isDirectCliPromptTarget(words, opts);
}

function isSafeHandoffRelPath(relPath) {
  if (typeof relPath !== 'string' || relPath.length === 0 || relPath.length > 1024 || relPath.includes('\0')) {
    return false;
  }
  if (isAbsolute(relPath) || relPath.startsWith('/') || relPath.startsWith('\\') || /^[a-zA-Z]:/.test(relPath)) {
    return false;
  }
  return !relPath.split(/[\\/]/).includes('..');
}

function isStrictUtcRfc3339(isoString) {
  if (typeof isoString !== 'string') return false;
  const match = HANDOFF_RFC3339_UTC_RE.exec(isoString);
  if (!match) return false;
  const year = Number(match[1]);
  const month = Number(match[2]);
  const day = Number(match[3]);
  const hour = Number(match[4]);
  const minute = Number(match[5]);
  const second = Number(match[6]);
  if (month < 1 || month > 12 || hour > 23 || minute > 59 || second > 59) return false;
  const d = new Date(0);
  d.setUTCFullYear(year, month - 1, day);
  d.setUTCHours(hour, minute, second, 0);
  return (
    d.getUTCFullYear() === year
    && d.getUTCMonth() === month - 1
    && d.getUTCDate() === day
    && d.getUTCHours() === hour
    && d.getUTCMinutes() === minute
    && d.getUTCSeconds() === second
  );
}

function commandStem(arg) {
  return basename(arg).replace(/\.[^.]+$/, '').toLowerCase();
}

function wrapperCommandName(arg) {
  if (typeof arg !== 'string') return null;
  const trimmed = arg.trim();
  if (trimmed.length === 0) return null;
  const hasSep = trimmed.includes('/') || trimmed.includes('\\');
  if (hasSep) {
    const isSystemPath = trimmed.startsWith('/usr/')
      || trimmed.startsWith('/bin/')
      || trimmed.startsWith('/sbin/')
      || trimmed.startsWith('/opt/');
    if (!isSystemPath) return null;
  }
  const fname = basename(trimmed).toLowerCase();
  const base = fname.endsWith('.exe') ? fname.slice(0, -4) : fname;
  if (['env', 'command', 'exec', 'nohup', 'time', 'nice', 'stdbuf', 'timeout'].includes(base)) {
    return base;
  }
  return null;
}

function isShellExecutable(arg) {
  if (typeof arg !== 'string') return false;
  const fname = basename(arg.trim()).toLowerCase();
  const base = fname.endsWith('.exe') ? fname.slice(0, -4) : fname;
  return SHELL_LAUNCHERS.has(base);
}

function shellScriptHasIndirectLauncher(script) {
  if (typeof script !== 'string') return false;
  const tokens = script
    .split(/[\s;&|()]+/)
    .map(t => t.replace(/^['"]+|['"]+$/g, ''))
    .filter(Boolean);
  for (let i = 0; i < tokens.length; i += 1) {
    if (
      INDIRECT_LAUNCHERS.has(commandStem(tokens[i]))
      && tokens.slice(i + 1).some(a => a === 'run' || a === 'run-script')
    ) {
      return true;
    }
  }
  return false;
}

function unwrapCommandWrappers(program, depth = 0) {
  if (!Array.isArray(program) || program.length === 0 || depth > 8) return { ok: false, idx: -1, split: false };
  let idx = 0;
  let steps = 0;
  while (idx < program.length && steps <= program.length) {
    steps += 1;
    const raw = program[idx];
    if (typeof raw !== 'string' || raw.trim().length === 0) return { ok: false, idx: -1, split: false };
    const wrapper = wrapperCommandName(raw);
    if (!wrapper) return { ok: true, idx, split: false };
    if (wrapper === 'env') {
      idx += 1;
      while (idx < program.length) {
        const arg = program[idx];
        if (typeof arg !== 'string') return { ok: false, idx: -1, split: false };
        if (arg === '--') { idx += 1; break; }
        if (arg === '--split-string') {
          const splitVal = program[idx + 1];
          if (typeof splitVal !== 'string') return { ok: false, idx: -1, split: true };
          const expanded = [...splitVal.trim().split(/\s+/).filter(Boolean), ...program.slice(idx + 2)];
          return { ok: !isIndirectLauncher(expanded, depth + 1), idx, split: true };
        }
        if (arg.startsWith('--split-string=')) {
          const splitVal = arg.slice('--split-string='.length);
          const expanded = [...splitVal.trim().split(/\s+/).filter(Boolean), ...program.slice(idx + 1)];
          return { ok: !isIndirectLauncher(expanded, depth + 1), idx, split: true };
        }
        if (arg.startsWith('--')) {
          if (['--unset', '--chdir', '--argv0'].includes(arg)) {
            if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
            idx += 2;
            continue;
          }
          if (
            ['--ignore-environment', '--null', '--debug', '--list-signal-handling'].includes(arg)
            || arg.startsWith('--unset=')
            || arg.startsWith('--chdir=')
            || arg.startsWith('--argv0=')
            || arg.startsWith('--block-signal')
            || arg.startsWith('--default-signal')
            || arg.startsWith('--ignore-signal')
          ) {
            idx += 1;
            continue;
          }
          return { ok: false, idx: -1, split: false };
        }
        if (arg.startsWith('-') && arg.length > 1) {
          let consumedNext = false;
          for (let ci = 1; ci < arg.length; ci += 1) {
            const ch = arg[ci];
            if (ch === 'i' || ch === '0' || ch === 'v') continue;
            if (ch === 'u' || ch === 'C' || ch === 'P' || ch === 'a') {
              if (ci + 1 === arg.length) {
                if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
                consumedNext = true;
              }
              break;
            }
            if (ch === 'S') {
              const attached = arg.slice(ci + 1);
              const splitVal = attached.length > 0 ? attached : program[idx + 1];
              if (typeof splitVal !== 'string') return { ok: false, idx: -1, split: true };
              const restStart = attached.length > 0 ? idx + 1 : idx + 2;
              const expanded = [...splitVal.trim().split(/\s+/).filter(Boolean), ...program.slice(restStart)];
              return { ok: !isIndirectLauncher(expanded, depth + 1), idx, split: true };
            }
            return { ok: false, idx: -1, split: false };
          }
          idx += consumedNext ? 2 : 1;
          continue;
        }
        if (/^[^-=][^=]*=/.test(arg)) { idx += 1; continue; }
        break;
      }
      continue;
    }
    if (wrapper === 'command') {
      idx += 1;
      while (idx < program.length) {
        const arg = program[idx];
        if (arg === '--') { idx += 1; break; }
        if (typeof arg === 'string' && arg.startsWith('-') && arg.length > 1) {
          if (/^-[pvV]+$/.test(arg)) { idx += 1; continue; }
          return { ok: false, idx: -1, split: false };
        }
        break;
      }
      continue;
    }
    if (wrapper === 'exec') {
      idx += 1;
      while (idx < program.length) {
        const arg = program[idx];
        if (arg === '--') { idx += 1; break; }
        if (typeof arg === 'string' && arg.startsWith('-') && arg.length > 1) {
          let consumedNext = false;
          for (let ci = 1; ci < arg.length; ci += 1) {
            const ch = arg[ci];
            if (ch === 'c' || ch === 'l') continue;
            if (ch === 'a') {
              if (ci + 1 === arg.length) {
                if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
                consumedNext = true;
              }
              break;
            }
            return { ok: false, idx: -1, split: false };
          }
          idx += consumedNext ? 2 : 1;
          continue;
        }
        break;
      }
      continue;
    }
    if (wrapper === 'nohup') {
      idx += 1;
      if (program[idx] === '--') idx += 1;
      else if (typeof program[idx] === 'string' && program[idx].startsWith('-')) {
        return { ok: false, idx: -1, split: false };
      }
      continue;
    }
    if (wrapper === 'time') {
      idx += 1;
      while (idx < program.length) {
        const arg = program[idx];
        if (arg === '--') { idx += 1; break; }
        if (typeof arg === 'string' && arg.startsWith('--')) {
          if (arg === '--format' || arg === '--output') {
            if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
            idx += 2;
            continue;
          }
          if (
            ['--portability', '--verbose', '--append', '--quiet'].includes(arg)
            || arg.startsWith('--format=')
            || arg.startsWith('--output=')
          ) {
            idx += 1;
            continue;
          }
          return { ok: false, idx: -1, split: false };
        }
        if (typeof arg === 'string' && arg.startsWith('-') && arg.length > 1) {
          let consumedNext = false;
          for (let ci = 1; ci < arg.length; ci += 1) {
            const ch = arg[ci];
            if (ch === 'p' || ch === 'v' || ch === 'a' || ch === 'q') continue;
            if (ch === 'f' || ch === 'o') {
              if (ci + 1 === arg.length) {
                if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
                consumedNext = true;
              }
              break;
            }
            return { ok: false, idx: -1, split: false };
          }
          idx += consumedNext ? 2 : 1;
          continue;
        }
        break;
      }
      continue;
    }
    if (wrapper === 'nice') {
      idx += 1;
      while (idx < program.length) {
        const arg = program[idx];
        if (arg === '--') { idx += 1; break; }
        if (arg === '--adjustment') {
          if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
          idx += 2;
          continue;
        }
        if (typeof arg === 'string' && arg.startsWith('--adjustment=')) { idx += 1; continue; }
        if (typeof arg === 'string' && arg.startsWith('-') && arg.length > 1) {
          if (arg === '-n') {
            if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
            idx += 2;
            continue;
          }
          if (arg.startsWith('-n') || /^-\+?\d+$/.test(arg)) { idx += 1; continue; }
          return { ok: false, idx: -1, split: false };
        }
        break;
      }
      continue;
    }
    if (wrapper === 'stdbuf') {
      idx += 1;
      while (idx < program.length) {
        const arg = program[idx];
        if (arg === '--') { idx += 1; break; }
        if (arg === '--input' || arg === '--output' || arg === '--error') {
          if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
          idx += 2;
          continue;
        }
        if (typeof arg === 'string' && (arg.startsWith('--input=') || arg.startsWith('--output=') || arg.startsWith('--error='))) {
          idx += 1;
          continue;
        }
        if (typeof arg === 'string' && /^-[ioe]/.test(arg)) {
          if (arg.length === 2) {
            if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
            idx += 2;
          } else {
            idx += 1;
          }
          continue;
        }
        if (typeof arg === 'string' && arg.startsWith('-')) return { ok: false, idx: -1, split: false };
        break;
      }
      continue;
    }
    if (wrapper === 'timeout') {
      idx += 1;
      while (idx < program.length) {
        const arg = program[idx];
        if (arg === '--') { idx += 1; break; }
        if (arg === '--kill-after' || arg === '--signal') {
          if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
          idx += 2;
          continue;
        }
        if (
          ['--preserve-status', '--foreground', '--verbose'].includes(arg)
          || (typeof arg === 'string' && (arg.startsWith('--kill-after=') || arg.startsWith('--signal=')))
        ) {
          idx += 1;
          continue;
        }
        if (typeof arg === 'string' && arg.startsWith('-') && arg.length > 1) {
          let consumedNext = false;
          for (let ci = 1; ci < arg.length; ci += 1) {
            const ch = arg[ci];
            if (ch === 'v') continue;
            if (ch === 'k' || ch === 's') {
              if (ci + 1 === arg.length) {
                if (idx + 1 >= program.length) return { ok: false, idx: -1, split: false };
                consumedNext = true;
              }
              break;
            }
            return { ok: false, idx: -1, split: false };
          }
          idx += consumedNext ? 2 : 1;
          continue;
        }
        break;
      }
      if (idx >= program.length) return { ok: false, idx: -1, split: false };
      idx += 1; // duration argument
      continue;
    }
    break;
  }
  return { ok: false, idx: -1, split: false };
}

function isIndirectLauncher(program, depth = 0) {
  const unwrapped = unwrapCommandWrappers(program, depth);
  if (!unwrapped.ok) return true;
  if (unwrapped.split) return false;
  const idx = unwrapped.idx;
  if (idx < 0 || idx >= program.length) return true;
  const eff = program.slice(idx);
  const effFirst = eff[0];
  if (typeof effFirst !== 'string' || effFirst.trim().length === 0) return true;
  const effStem = commandStem(effFirst);
  if (INDIRECT_LAUNCHERS.has(effStem) && eff.slice(1).some(arg => arg === 'run' || arg === 'run-script')) {
    return true;
  }
  if (isShellExecutable(effFirst)) {
    let i = 1;
    let sawC = false;
    while (i < eff.length) {
      const arg = eff[i];
      if (arg === '--') { i += 1; break; }
      if (/^[+-][A-Za-z]+$/.test(arg)) {
        const flags = arg.slice(1);
        if (arg.startsWith('-') && flags.includes('c')) sawC = true;
        if (flags.includes('o') || flags.includes('O')) i += 2;
        else i += 1;
        continue;
      }
      if (arg.startsWith('--')) { i += 1; continue; }
      break;
    }
    if (sawC) {
      return shellScriptHasIndirectLauncher(eff[i]);
    }
  }
  return false;
}

function isStrictlySortedUtf8(arr) {
  for (let i = 1; i < arr.length; i += 1) {
    if (Buffer.compare(Buffer.from(arr[i - 1], 'utf8'), Buffer.from(arr[i], 'utf8')) >= 0) {
      return false;
    }
  }
  return true;
}

function findProgramArtifactIndex(program, cmdIdx) {
  const exe = program[cmdIdx];
  const exeStem = commandStem(exe);
  if (exeStem === 'java') {
    const jarPos = program.indexOf('-jar', cmdIdx + 1);
    return (jarPos !== -1 && jarPos + 1 < program.length) ? jarPos + 1 : null;
  }
  if (exeStem === 'dotnet') {
    for (let i = cmdIdx + 1; i < program.length; i += 1) {
      const arg = program[i];
      if (arg === 'exec') continue;
      if ([
        '--additionalprobingpath',
        '--additional-deps',
        '--depsfile',
        '--fx-version',
        '--roll-forward',
        '--runtimeconfig',
      ].includes(arg)) { i += 1; continue; }
      if (arg === '--') return (i + 1 < program.length && program[i + 1].toLowerCase().endsWith('.dll')) ? i + 1 : null;
      if (arg.startsWith('-')) continue;
      return arg.toLowerCase().endsWith('.dll') ? i : null;
    }
    return null;
  }
  if (
    ['node', 'python', 'python3', 'py', 'deno', 'ruby', 'bash', 'sh'].includes(exeStem)
    || /^python3(?:\.?\d+)$/.test(exeStem)
  ) {
    for (let i = cmdIdx + 1; i < program.length; i += 1) {
      const arg = program[i];
      if (['-c', '-e', '--eval', '-m', '-'].includes(arg)) return null;
      if (['-r', '--require', '--import', '--loader', '-W', '-X'].includes(arg)) { i += 1; continue; }
      if (arg === '--') return (i + 1 < program.length) ? i + 1 : null;
      if (arg === 'run' && exeStem === 'deno') continue;
      if (arg.startsWith('-')) continue;
      return i;
    }
    return null;
  }
  if (exe.includes('/') || exe.includes('\\')) {
    return cmdIdx;
  }
  return null;
}

function isBundledPythonDoorWithoutFileTarget(realWorktree, kind, program) {
  if (kind !== 'door') return false;
  const unwrapped = unwrapCommandWrappers(program, 0);
  if (!unwrapped.ok || unwrapped.split) return false;
  const artifactIdx = findProgramArtifactIndex(program, unwrapped.idx);
  if (artifactIdx === null || basename(program[artifactIdx]) !== 'door-v2-py.py') {
    return false;
  }
  const idx = artifactIdx + 1;
  let targetIdx = -1;
  if (program[idx] === '--root') targetIdx = idx + 2;
  else if (typeof program[idx] === 'string' && program[idx].startsWith('--root=')) targetIdx = idx + 1;
  else return false;
  if (targetIdx >= program.length) return true;
  const raw = program[targetIdx];
  if (typeof raw !== 'string' || raw.length === 0) return false;
  const candidate = isAbsolute(raw) ? raw : resolve(realWorktree, raw);
  try {
    return statSync(realpathSync(candidate)).isDirectory();
  } catch {
    return false;
  }
}

function collectSetupReferencedFiles(cleanSetup) {
  const out = new Set();
  if (typeof cleanSetup.file === 'string') {
    out.add(cleanSetup.file.replace(/\\/g, '/'));
  }
  if (cleanSetup.modules && typeof cleanSetup.modules === 'object') {
    for (const mod of Object.values(cleanSetup.modules)) {
      if (!mod.swap && typeof mod.file === 'string') {
        out.add(mod.file.replace(/\\/g, '/'));
      }
      if (mod.errors && typeof mod.errors === 'object') {
        for (const targetType of Object.values(mod.errors)) {
          const hashIdx = targetType.indexOf('#');
          if (hashIdx > 0) {
            out.add(targetType.slice(0, hashIdx).replace(/\\/g, '/'));
          }
        }
      }
    }
  }
  return out;
}

function verifyHandoffLaunchFilesPinned(realWorktree, realCwd, kind, program, pinnedFileSet) {
  const unwrapped = unwrapCommandWrappers(program, 0);
  if (!unwrapped.ok || unwrapped.split) return false;
  const cmdIdx = unwrapped.idx;
  const exe = program[cmdIdx];
  const artifactIdx = findProgramArtifactIndex(program, cmdIdx);

  let bundledDoorScriptIdx = null;
  let bundledDoorKind = null;
  if (kind === 'door' && artifactIdx !== null) {
    const scriptName = basename(program[artifactIdx]);
    if (scriptName === 'door-v2-js.mjs') {
      bundledDoorScriptIdx = artifactIdx;
      bundledDoorKind = 'js';
    } else if (scriptName === 'door-v2-py.py') {
      bundledDoorScriptIdx = artifactIdx;
      bundledDoorKind = 'python';
    }
  }

  let doorTargetIdx = null;
  if (bundledDoorScriptIdx !== null) {
    const idx = bundledDoorScriptIdx + 1;
    let rootArg = null;
    let targetIdx = -1;
    if (program[idx] === '--root') {
      rootArg = program[idx + 1];
      targetIdx = idx + 2;
    } else if (typeof program[idx] === 'string' && program[idx].startsWith('--root=')) {
      rootArg = program[idx].slice('--root='.length);
      targetIdx = idx + 1;
    } else {
      return false;
    }
    if (typeof rootArg !== 'string') return false;
    try {
      if (realpathSync(rootArg) !== realWorktree) return false;
    } catch {
      return false;
    }
    if (program.slice(targetIdx).some(a => a === '--root' || (typeof a === 'string' && a.startsWith('--root=')))) {
      return false;
    }
    if (targetIdx < program.length) {
      if (program.length !== targetIdx + 1) return false;
      if (typeof program[targetIdx] !== 'string' || program[targetIdx].startsWith('-')) return false;
      doorTargetIdx = targetIdx;
    } else if (bundledDoorKind === 'js') {
      return false;
    }
  }

  const checkPinnedFile = (raw, mustBeInWorktree) => {
    if (typeof raw !== 'string' || raw.length === 0 || raw.includes('\0') || raw.split(/[\\/]/).includes('..')) {
      return false;
    }
    const candidate = isAbsolute(raw) ? raw : resolve(realCwd, raw);
    let canon;
    try {
      canon = realpathSync(candidate);
      if (!statSync(canon).isFile()) return false;
    } catch {
      return false;
    }
    if (isContainedOrSameDir(realWorktree, canon) && canon !== realWorktree) {
      const rel = relative(realWorktree, canon).split(sep).join('/');
      return pinnedFileSet.has(rel);
    }
    return !mustBeInWorktree;
  };

  const checkPythonDoorTarget = (raw) => {
    if (typeof raw !== 'string' || raw.length === 0 || raw.includes('\0') || raw.split(/[\\/]/).includes('..')) {
      return false;
    }
    const candidate = isAbsolute(raw) ? raw : resolve(realWorktree, raw);
    let canon;
    let st;
    try {
      canon = realpathSync(candidate);
      st = statSync(canon);
    } catch {
      return false;
    }
    if (!isContainedOrSameDir(realWorktree, canon)) return false;
    if (st.isDirectory()) return true;
    if (!st.isFile()) return false;
    const rel = relative(realWorktree, canon).split(sep).join('/');
    return pinnedFileSet.has(rel);
  };

  if (exe.includes('/') || exe.includes('\\')) {
    if (!checkPinnedFile(exe, !isAbsolute(exe))) return false;
  }
  if (bundledDoorScriptIdx !== null) {
    if (!checkPinnedFile(program[bundledDoorScriptIdx], !isAbsolute(program[bundledDoorScriptIdx]))) return false;
    if (bundledDoorKind === 'js') {
      if (!checkPinnedFile(program[doorTargetIdx], true)) return false;
    } else if (doorTargetIdx !== null) {
      if (!checkPythonDoorTarget(program[doorTargetIdx])) return false;
    }
  } else if (artifactIdx !== null && artifactIdx !== cmdIdx) {
    if (!checkPinnedFile(program[artifactIdx], true)) return false;
  }
  return true;
}

function isContainedOrSameDir(worktree, candidateCwd) {
  const rel = relative(worktree, candidateCwd);
  if (rel === '') return true;
  return !isAbsolute(rel) && rel !== '..' && !rel.startsWith('..' + sep);
}

const HANDOFF_DB_RETURN_SHAPES = new Set([
  'rows',
  'row',
  'tuples',
  'tuple',
  'scalar',
  'columns',
  'row_count',
  'changes',
  'last_insert_id',
  'none',
  'raw',
]);

function sanitizeDoorDbReturns(rawReturns) {
  if (!rawReturns || typeof rawReturns !== 'object' || Array.isArray(rawReturns)) return undefined;
  const entries = Object.entries(rawReturns);
  if (entries.length > 256) return undefined;
  const clean = {};
  for (const [fnName, shapeSpec] of entries) {
    if (
      FORBIDDEN_HANDOFF_KEYS.has(fnName)
      || fnName.length === 0
      || fnName.length > 256
      || fnName.includes('\0')
    ) {
      return undefined;
    }
    if (typeof shapeSpec === 'string') {
      if (!HANDOFF_DB_RETURN_SHAPES.has(shapeSpec)) return undefined;
      clean[fnName] = shapeSpec;
    } else if (shapeSpec && typeof shapeSpec === 'object' && !Array.isArray(shapeSpec)) {
      const fields = Object.entries(shapeSpec);
      if (fields.length === 0 || fields.length > 32) return undefined;
      const cleanFields = {};
      for (const [fieldName, fieldShape] of fields) {
        if (
          FORBIDDEN_HANDOFF_KEYS.has(fieldName)
          || fieldName.length === 0
          || fieldName.length > 128
          || fieldName.includes('\0')
          || typeof fieldShape !== 'string'
          || !HANDOFF_DB_RETURN_SHAPES.has(fieldShape)
        ) {
          return undefined;
        }
        cleanFields[fieldName] = fieldShape;
      }
      clean[fnName] = cleanFields;
    } else {
      return undefined;
    }
  }
  return clean;
}

function sanitizeDoorSubstitution(rawSub) {
  if (!rawSub || typeof rawSub !== 'object' || Array.isArray(rawSub)) return undefined;
  const allowed = new Set(['kind', 'prompt', 'resource', 'returns']);
  for (const k of Object.keys(rawSub)) {
    if (FORBIDDEN_HANDOFF_KEYS.has(k) || !allowed.has(k)) return undefined;
  }
  if (rawSub.kind === 'prompt') {
    if (
      typeof rawSub.prompt !== 'string'
      || rawSub.prompt.length === 0
      || rawSub.prompt.length > 512
      || rawSub.prompt.includes('\0')
      || (rawSub.resource !== undefined && rawSub.resource !== null)
      || (rawSub.returns !== undefined && rawSub.returns !== null)
    ) {
      return undefined;
    }
    return { kind: 'prompt', prompt: rawSub.prompt };
  }
  if (rawSub.kind === 'database') {
    if (
      typeof rawSub.resource !== 'string'
      || !HANDOFF_DB_IDENT_RE.test(rawSub.resource)
      || (rawSub.prompt !== undefined && rawSub.prompt !== null)
    ) {
      return undefined;
    }
    const out = { kind: 'database', resource: rawSub.resource };
    if (rawSub.returns !== undefined && rawSub.returns !== null) {
      const cleanReturns = sanitizeDoorDbReturns(rawSub.returns);
      if (!cleanReturns) return undefined;
      if (Object.keys(cleanReturns).length > 0) out.returns = cleanReturns;
    }
    return out;
  }
  return undefined;
}

function sanitizeDoorSetup(rawSetup) {
  if (!rawSetup || typeof rawSetup !== 'object' || Array.isArray(rawSetup)) return undefined;
  const allowedKeys = new Set([
    'modules', 'file', 'export', 'params', 'imports', 'substitutions',
    'file_hashes', 'fixed_time', 'record', 'declared_errors',
  ]);
  for (const k of Object.keys(rawSetup)) {
    if (FORBIDDEN_HANDOFF_KEYS.has(k) || !allowedKeys.has(k)) return undefined;
  }
  const clean = {};
  if (rawSetup.file !== undefined) {
    if (!isSafeHandoffRelPath(rawSetup.file)) return undefined;
    clean.file = rawSetup.file;
  }
  if (rawSetup.export !== undefined) {
    if (typeof rawSetup.export !== 'string' || rawSetup.export.length === 0 || rawSetup.export.length > 256 || rawSetup.export.includes('\0')) {
      return undefined;
    }
    clean.export = rawSetup.export;
  }
  if (rawSetup.params !== undefined) {
    if (
      !Array.isArray(rawSetup.params)
      || rawSetup.params.length > 64
      || rawSetup.params.some(p => typeof p !== 'string' || p.length === 0 || p.length > 256 || p.includes('\0'))
    ) {
      return undefined;
    }
    clean.params = [...rawSetup.params];
  }
  if (rawSetup.imports !== undefined) {
    if (!rawSetup.imports || typeof rawSetup.imports !== 'object' || Array.isArray(rawSetup.imports)) return undefined;
    const entries = Object.entries(rawSetup.imports);
    if (entries.length > 256) return undefined;
    const cleanImports = {};
    for (const [ik, iv] of entries) {
      if (
        FORBIDDEN_HANDOFF_KEYS.has(ik)
        || ik.length === 0
        || ik.length > 512
        || ik.includes('\0')
        || typeof iv !== 'string'
        || iv.length === 0
        || iv.length > 512
        || iv.includes('\0')
      ) {
        return undefined;
      }
      cleanImports[ik] = iv;
    }
    clean.imports = cleanImports;
  }
  if (rawSetup.substitutions !== undefined) {
    if (!rawSetup.substitutions || typeof rawSetup.substitutions !== 'object' || Array.isArray(rawSetup.substitutions)) {
      return undefined;
    }
    const entries = Object.entries(rawSetup.substitutions);
    if (entries.length > 256) return undefined;
    const cleanSubs = {};
    for (const [spec, sub] of entries) {
      if (FORBIDDEN_HANDOFF_KEYS.has(spec) || spec.length === 0 || spec.length > 512 || spec.includes('\0')) {
        return undefined;
      }
      const cleanSub = sanitizeDoorSubstitution(sub);
      if (!cleanSub) return undefined;
      cleanSubs[spec] = cleanSub;
    }
    clean.substitutions = cleanSubs;
  }
  if (rawSetup.modules !== undefined) {
    if (!rawSetup.modules || typeof rawSetup.modules !== 'object' || Array.isArray(rawSetup.modules)) return undefined;
    const entries = Object.entries(rawSetup.modules);
    if (entries.length > 256) return undefined;
    const allowedModKeys = new Set(['file', 'operations', 'swap', 'errors']);
    const cleanMods = {};
    for (const [promptKey, mod] of entries) {
      if (FORBIDDEN_HANDOFF_KEYS.has(promptKey) || !isSafeHandoffRelPath(promptKey)) return undefined;
      if (!mod || typeof mod !== 'object' || Array.isArray(mod)) return undefined;
      for (const mk of Object.keys(mod)) {
        if (FORBIDDEN_HANDOFF_KEYS.has(mk) || !allowedModKeys.has(mk)) return undefined;
      }
      if (!isSafeHandoffRelPath(mod.file)) return undefined;
      const cleanMod = { file: mod.file };
      if (mod.operations !== undefined) {
        if (!mod.operations || typeof mod.operations !== 'object' || Array.isArray(mod.operations)) return undefined;
        const opEntries = Object.entries(mod.operations);
        if (opEntries.length > 256) return undefined;
        const cleanOps = {};
        for (const [opName, opParams] of opEntries) {
          if (
            FORBIDDEN_HANDOFF_KEYS.has(opName)
            || opName.length === 0
            || opName.length > 256
            || opName.includes('\0')
            || !Array.isArray(opParams)
            || opParams.length > 64
            || opParams.some(p => typeof p !== 'string' || p.length === 0 || p.length > 256 || p.includes('\0'))
          ) {
            return undefined;
          }
          cleanOps[opName] = [...opParams];
        }
        cleanMod.operations = cleanOps;
      }
      if (mod.swap !== undefined && mod.swap !== null) {
        const cleanSwap = sanitizeDoorSubstitution(mod.swap);
        if (!cleanSwap) return undefined;
        cleanMod.swap = cleanSwap;
      }
      if (mod.errors !== undefined) {
        if (!mod.errors || typeof mod.errors !== 'object' || Array.isArray(mod.errors)) return undefined;
        const errEntries = Object.entries(mod.errors);
        if (errEntries.length > 256) return undefined;
        const cleanErrs = {};
        for (const [code, targetType] of errEntries) {
          if (
            FORBIDDEN_HANDOFF_KEYS.has(code)
            || !HANDOFF_ERROR_CODE_RE.test(code)
            || code.startsWith('door-')
            || typeof targetType !== 'string'
            || targetType.length === 0
            || targetType.length > 1024
            || targetType.includes('\0')
          ) {
            return undefined;
          }
          const hashIdx = targetType.indexOf('#');
          if (hashIdx <= 0 || hashIdx >= targetType.length - 1) return undefined;
          const errFile = targetType.slice(0, hashIdx);
          const errSym = targetType.slice(hashIdx + 1);
          if (!isSafeHandoffRelPath(errFile) || errSym.length === 0) return undefined;
          cleanErrs[code] = targetType;
        }
        cleanMod.errors = cleanErrs;
      }
      cleanMods[promptKey] = cleanMod;
    }
    clean.modules = cleanMods;
  }
  if (rawSetup.file_hashes !== undefined) {
    if (!rawSetup.file_hashes || typeof rawSetup.file_hashes !== 'object' || Array.isArray(rawSetup.file_hashes)) {
      return undefined;
    }
    const entries = Object.entries(rawSetup.file_hashes);
    if (entries.length === 0 || entries.length > 256) return undefined;
    const cleanSetupHashes = {};
    for (const [fp, fh] of entries) {
      if (
        FORBIDDEN_HANDOFF_KEYS.has(fp)
        || !isSafeHandoffRelPath(fp)
        || typeof fh !== 'string'
        || !/^[0-9a-fA-F]{64}$/.test(fh)
      ) {
        return undefined;
      }
      cleanSetupHashes[fp] = fh;
    }
    clean.file_hashes = cleanSetupHashes;
  }
  if (rawSetup.fixed_time !== undefined) {
    if (!isStrictUtcRfc3339(rawSetup.fixed_time)) return undefined;
    clean.fixed_time = rawSetup.fixed_time;
  }
  if (rawSetup.record !== undefined) {
    if (typeof rawSetup.record !== 'boolean') return undefined;
    clean.record = rawSetup.record;
  }
  if (rawSetup.declared_errors !== undefined) {
    if (
      !Array.isArray(rawSetup.declared_errors)
      || rawSetup.declared_errors.length > 256
      || rawSetup.declared_errors.some(c => typeof c !== 'string' || !HANDOFF_ERROR_CODE_RE.test(c) || c.startsWith('door-'))
    ) {
      return undefined;
    }
    clean.declared_errors = [...rawSetup.declared_errors];
  }
  return clean;
}

/**
 * Validates and clones a host-to-client RealCodeHandoff (`payload.real_code`).
 * Fails closed (returns `undefined`) whenever missing, empty, or malformed.
 */
export function sanitizeRealCodeHandoff(raw, { allowUnverified = false } = {}) {
  if (!raw || typeof raw !== 'object' || Array.isArray(raw)) return undefined;
  const allowedTop = new Set(['schema_version', 'commit', 'worktree', 'units']);
  for (const k of Object.keys(raw)) {
    if (FORBIDDEN_HANDOFF_KEYS.has(k) || !allowedTop.has(k)) return undefined;
  }
  if (raw.schema_version !== REAL_CODE_HANDOFF_SCHEMA_VERSION) return undefined;
  if (typeof raw.commit !== 'string' || !HANDOFF_COMMIT_RE.test(raw.commit)) {
    return undefined;
  }
  if (
    typeof raw.worktree !== 'string'
    || raw.worktree.length === 0
    || raw.worktree.length > 1024
    || raw.worktree.includes('\0')
    || !isAbsolute(raw.worktree)
  ) {
    return undefined;
  }
  let realWorktree;
  try {
    realWorktree = realpathSync(raw.worktree);
    if (!statSync(realWorktree).isDirectory()) return undefined;
  } catch {
    return undefined;
  }
  if (realWorktree.length > 1024) return undefined;
  if (!raw.units || typeof raw.units !== 'object' || Array.isArray(raw.units)) return undefined;
  const entries = Object.entries(raw.units);
  if (entries.length === 0 || entries.length > 256) return undefined;
  const cleanUnits = {};
  const allowedUnit = new Set([
    'prompt', 'state', 'kind', 'program', 'cwd', 'env', 'operations', 'files', 'file_hashes', 'setup',
  ]);
  for (const [key, unit] of entries) {
    if (FORBIDDEN_HANDOFF_KEYS.has(key) || !isSafeHandoffRelPath(key)) return undefined;
    if (!unit || typeof unit !== 'object' || Array.isArray(unit)) return undefined;
    for (const k of Object.keys(unit)) {
      if (FORBIDDEN_HANDOFF_KEYS.has(k) || !allowedUnit.has(k)) return undefined;
    }
    if (unit.prompt !== key) return undefined;
    const stateOk = unit.state === 'ready'
      || unit.state === 'declared-unowned'
      || (allowUnverified && unit.state === 'unverified');
    if (!stateOk) return undefined;
    if (!REAL_CODE_KINDS.has(unit.kind)) return undefined;
    if (
      !Array.isArray(unit.program)
      || unit.program.length === 0
      || unit.program.some(a => typeof a !== 'string' || a.includes('\0'))
      || isIndirectLauncher(unit.program)
    ) {
      return undefined;
    }
    if (
      typeof unit.cwd !== 'string'
      || unit.cwd.length === 0
      || unit.cwd.length > 1024
      || unit.cwd.includes('\0')
      || !isAbsolute(unit.cwd)
      || !isContainedOrSameDir(raw.worktree, unit.cwd)
    ) {
      return undefined;
    }
    let realCwd;
    try {
      realCwd = realpathSync(unit.cwd);
      if (!statSync(realCwd).isDirectory() || !isContainedOrSameDir(realWorktree, realCwd)) {
        return undefined;
      }
    } catch {
      return undefined;
    }
    if (realCwd.length > 1024) return undefined;
    if (!unit.env || typeof unit.env !== 'object' || Array.isArray(unit.env)) return undefined;
    const cleanEnv = {};
    for (const [ek, ev] of Object.entries(unit.env)) {
      if (
        FORBIDDEN_HANDOFF_KEYS.has(ek)
        || ek.length === 0
        || ek.includes('\0')
        || ek.includes('=')
        || typeof ev !== 'string'
        || ev.includes('\0')
      ) {
        return undefined;
      }
      cleanEnv[ek] = ev;
    }
    if (
      !Array.isArray(unit.operations)
      || unit.operations.some(op => typeof op !== 'string' || op.length === 0 || op.length > 256 || op.includes('\0'))
      || !isStrictlySortedUtf8(unit.operations)
    ) {
      return undefined;
    }
    if (!Array.isArray(unit.files) || !isStrictlySortedUtf8(unit.files)) return undefined;
    const fileSet = new Set();
    for (const f of unit.files) {
      if (!isSafeHandoffRelPath(f) || fileSet.has(f)) return undefined;
      fileSet.add(f);
    }
    if (!unit.file_hashes || typeof unit.file_hashes !== 'object' || Array.isArray(unit.file_hashes)) {
      return undefined;
    }
    const cleanHashes = {};
    const hashEntries = Object.entries(unit.file_hashes);
    if (hashEntries.length !== fileSet.size) return undefined;
    const MAX_HANDOFF_FILE_BYTES = 64 * 1024 * 1024;
    for (const [fhPath, fhVal] of hashEntries) {
      if (
        FORBIDDEN_HANDOFF_KEYS.has(fhPath)
        || !fileSet.has(fhPath)
        || typeof fhVal !== 'string'
        || !/^[0-9a-f]{64}$/.test(fhVal)
      ) {
        return undefined;
      }
      try {
        const canonFile = realpathSync(resolve(realWorktree, fhPath));
        if (!isContainedOrSameDir(realWorktree, canonFile) || canonFile === realWorktree) return undefined;
        const st = statSync(canonFile);
        if (!st.isFile() || st.size > MAX_HANDOFF_FILE_BYTES) return undefined;
        const actual = createHash('sha256').update(readFileSync(canonFile)).digest('hex');
        if (actual !== fhVal) return undefined;
      } catch {
        return undefined;
      }
      cleanHashes[fhPath] = fhVal;
    }
    if (!verifyHandoffLaunchFilesPinned(realWorktree, realCwd, unit.kind, unit.program, fileSet)) {
      return undefined;
    }
    let cleanSetup;
    if (unit.setup !== undefined) {
      if (unit.kind !== 'door') return undefined;
      cleanSetup = sanitizeDoorSetup(unit.setup);
      if (!cleanSetup) return undefined;
      const referenced = collectSetupReferencedFiles(cleanSetup);
      for (const rf of referenced) {
        if (!fileSet.has(rf)) return undefined;
      }
      if (cleanSetup.file_hashes) {
        for (const [fp, fh] of Object.entries(cleanSetup.file_hashes)) {
          const normFp = fp.replace(/\\/g, '/');
          if (!Object.prototype.hasOwnProperty.call(cleanHashes, normFp)) return undefined;
          if (cleanHashes[normFp].toLowerCase() !== fh.toLowerCase()) return undefined;
        }
      }
    }
    if (isBundledPythonDoorWithoutFileTarget(realWorktree, unit.kind, unit.program)) {
      if (!cleanSetup || !cleanSetup.file_hashes) return undefined;
      const referenced = collectSetupReferencedFiles(cleanSetup);
      if (referenced.size === 0) return undefined;
      const setupHashKeys = new Set(
        Object.keys(cleanSetup.file_hashes).map((k) => k.replace(/\\/g, '/')),
      );
      for (const rf of referenced) {
        if (!fileSet.has(rf) || !setupHashKeys.has(rf)) return undefined;
      }
    }
    cleanUnits[key] = {
      prompt: unit.prompt,
      state: unit.state,
      kind: unit.kind,
      program: [...unit.program],
      cwd: realCwd,
      env: cleanEnv,
      operations: [...unit.operations],
      files: [...unit.files],
      file_hashes: cleanHashes,
      ...(cleanSetup !== undefined ? { setup: cleanSetup } : {}),
    };
  }
  return {
    schema_version: REAL_CODE_HANDOFF_SCHEMA_VERSION,
    commit: raw.commit,
    worktree: realWorktree,
    units: cleanUnits,
  };
}

// ---------------------------------------------------------------------------
// SemVer parsing and comparison (handles X.Y.Z and prerelease identifiers)
// ---------------------------------------------------------------------------

/**
 * The interpreter checks `pdd test --target both` compares, one row per scenario.
 * Each check keeps only what the interpreter reported: `actual` is left out when the
 * check carried none, so a missing measurement is never mistaken for `null`.
 * `authoredIds` holds, per test file, the authored criterion ID for each uploaded one.
 */
export function measuredChecks(rows, criterionNames = {}, authoredIds = {}) {
  const own = (value, key) => value != null && Object.prototype.hasOwnProperty.call(value, key) && value[key] !== undefined;
  return (Array.isArray(rows) ? rows : []).filter(row => typeof row?.test === 'string').map(row => ({
    test: row.test,
    all_checks: (Array.isArray(row.all_checks) ? row.all_checks : []).map(check => ({
      step_id: check?.step_id ?? null,
      criterion_id: authoredIds?.[row.test]?.[check?.criterion_id] ?? criterionNames?.[check?.criterion_id] ?? check?.criterion_id ?? null,
      target: check?.target ?? null,
      path: check?.path ?? null,
      ...(typeof check?.json_path === 'string' ? { json_path: check.json_path } : {}),
      ...(typeof check?.op === 'string' ? { op: check.op } : {}),
      ...(own(check, 'expected') ? { expected: check.expected } : {}),
      ...(own(check, 'actual') ? { actual: check.actual } : {}),
      passed: check?.passed === true,
    })),
  }));
}

/** JSON text that writes BigInt values as exact integer digits. */
export function stringifyExact(value) {
  const marks = [];
  const tag = `bigint-${randomUUID()}-`;
  const text = JSON.stringify(value, (_key, item) => {
    if (typeof item !== 'bigint') return item;
    marks.push(item.toString());
    return `${tag}${marks.length - 1}`;
  });
  return marks.length ? text.replace(new RegExp(`"${tag}(\\d+)"`, 'g'), (_match, index) => marks[Number(index)]) : text;
}

export function parseSemver(raw) {
  if (typeof raw !== 'string') return null;
  const trimmed = raw.trim().replace(/^v/i, '');
  const match = /^(\d+)\.(\d+)\.(\d+)(?:-([0-9A-Za-z.-]+))?(?:\+[0-9A-Za-z.-]+)?$/.exec(trimmed);
  if (!match) return null;
  return {
    major: Number(match[1]),
    minor: Number(match[2]),
    patch: Number(match[3]),
    prerelease: match[4] ? match[4].split('.') : [],
    raw: trimmed,
  };
}

export function compareSemver(aRaw, bRaw) {
  const a = typeof aRaw === 'object' && aRaw !== null ? aRaw : parseSemver(aRaw);
  const b = typeof bRaw === 'object' && bRaw !== null ? bRaw : parseSemver(bRaw);
  if (!a && !b) return 0;
  if (!a) return -1;
  if (!b) return 1;
  for (const k of ['major', 'minor', 'patch']) {
    if (a[k] !== b[k]) return a[k] > b[k] ? 1 : -1;
  }
  const ap = a.prerelease;
  const bp = b.prerelease;
  if (ap.length === 0 && bp.length === 0) return 0;
  if (ap.length === 0) return 1;
  if (bp.length === 0) return -1;
  const len = Math.max(ap.length, bp.length);
  for (let i = 0; i < len; i += 1) {
    if (i >= ap.length) return -1;
    if (i >= bp.length) return 1;
    const ai = ap[i];
    const bi = bp[i];
    if (ai === bi) continue;
    const aNum = /^\d+$/.test(ai);
    const bNum = /^\d+$/.test(bi);
    if (aNum && bNum) return Number(ai) > Number(bi) ? 1 : -1;
    if (aNum) return -1;
    if (bNum) return 1;
    return ai > bi ? 1 : -1;
  }
  return 0;
}

export const RUNTIME_CLIENT_PACKAGE_NAME = '@promptdriven/runtime-client';
export const RUNTIME_CLIENT_MAX_MAJOR_EXCLUSIVE = 3;
export const RUNTIME_CLIENT_MIN_VERSION = '2.2.0';
export const RUNTIME_CLIENT_DEFAULT_SPEC =
  `${RUNTIME_CLIENT_PACKAGE_NAME}@>=${RUNTIME_CLIENT_MIN_VERSION} <${RUNTIME_CLIENT_MAX_MAJOR_EXCLUSIVE}.0.0`;

export function isWithinSemverCeiling(version) {
  const parsed = typeof version === 'object' && version !== null ? version : parseSemver(version);
  return Boolean(parsed && parsed.major < RUNTIME_CLIENT_MAX_MAJOR_EXCLUSIVE);
}

export function isHigherSemver(candidate, active) {
  const c = parseSemver(candidate);
  const a = parseSemver(active);
  if (!c) return false;
  if (!a) return true;
  return compareSemver(c, a) > 0;
}

export function resolveRefreshSpec({ env = process.env, spec = null } = {}) {
  if (typeof spec === 'string' && spec.trim()) return spec.trim();
  const hintRaw = env?.PDD_RUNTIME_CLIENT_HINT_VERSION?.trim();
  if (hintRaw) {
    const parsed = parseSemver(hintRaw);
    if (
      parsed
      && isWithinSemverCeiling(parsed)
      && compareSemver(parsed, RUNTIME_CLIENT_MIN_VERSION) >= 0
    ) {
      return `${RUNTIME_CLIENT_PACKAGE_NAME}@${parsed.raw}`;
    }
  }
  return RUNTIME_CLIENT_DEFAULT_SPEC;
}

// ---------------------------------------------------------------------------
// Managed ~/.pdd/runtime-client/ resolution & atomic refresh
// ---------------------------------------------------------------------------

export function managedRuntimeClientBase(env = process.env) {
  const override = env.PDD_RUNTIME_CLIENT_HOME?.trim();
  if (override) return resolve(override);
  const home = env.HOME?.trim() || env.USERPROFILE?.trim() || homedir();
  return join(resolve(home), '.pdd', 'runtime-client');
}

export function validateRuntimeClientDir(dir) {
  if (!dir) return null;
  const root = resolve(dir);
  const pkgPath = join(root, 'package.json');
  const indexPath = join(root, 'src', 'index.mjs');
  const runtimeIndexPath = join(root, 'src', 'runtime', 'index.mjs');
  if (!existsSync(pkgPath) || !existsSync(indexPath) || !existsSync(runtimeIndexPath)) return null;
  try {
    const pkg = JSON.parse(readFileSync(pkgPath, 'utf8'));
    if (pkg?.name !== '@promptdriven/runtime-client') return null;
    const parsed = parseSemver(pkg?.version);
    if (!parsed) return null;
    return { dir: root, version: parsed.raw };
  } catch {
    return null;
  }
}

export function findManagedRuntimeClient(env = process.env) {
  const base = managedRuntimeClientBase(env);
  for (const rel of [
    join(base, 'current', 'node_modules', '@promptdriven', 'runtime-client'),
    join(base, 'current'),
  ]) {
    const valid = validateRuntimeClientDir(rel);
    if (valid && isWithinSemverCeiling(valid.version)) return { ...valid, source: 'managed' };
  }
  return null;
}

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

export function findBundledRuntimeClient(env = process.env) {
  const candidates = [];
  const seen = new Set();
  const add = (source, dir) => {
    if (!dir) return;
    const abs = resolve(dir);
    if (seen.has(abs)) return;
    seen.add(abs);
    candidates.push([source, abs]);
  };
  add('vendor', join(HERE, 'vendor', 'runtime-client'));
  if (env.PDD_PACKAGE_ROOT) {
    add('package', resolvePackageDir(env.PDD_PACKAGE_ROOT));
    add('package', join(env.PDD_PACKAGE_ROOT, 'node_modules', '@promptdriven', 'runtime-client'));
  }
  add('package', resolvePackageDir());
  add('package', join(HERE, '..', 'node_modules', '@promptdriven', 'runtime-client'));
  for (const [source, dir] of candidates) {
    const valid = validateRuntimeClientDir(dir);
    if (valid) return { ...valid, source };
  }
  return null;
}

/**
 * Resolution priority:
 * 1. Explicit PDD_RUNTIME_CLIENT_PATH env override (fail-closed if set and invalid)
 * 2. Pre-resolved PDD_RESOLVED_RUNTIME_CLIENT_DIR from Rust manager
 * 3. Higher SemVer between managed ~/.pdd/runtime-client/current and bundled @promptdriven/runtime-client
 */
export function resolveRuntimeClientLocation(env = process.env) {
  const explicit = env.PDD_RUNTIME_CLIENT_PATH?.trim();
  if (explicit) {
    const valid = validateRuntimeClientDir(explicit);
    return valid ? { ...valid, source: 'env' } : null;
  }
  const preResolved = env.PDD_RESOLVED_RUNTIME_CLIENT_DIR?.trim();
  if (preResolved) {
    const valid = validateRuntimeClientDir(preResolved);
    if (valid) return { ...valid, source: env.PDD_RESOLVED_RUNTIME_CLIENT_SOURCE || 'resolved' };
  }
  const managed = findManagedRuntimeClient(env);
  const bundled = findBundledRuntimeClient(env);
  if (managed && bundled) {
    return compareSemver(managed.version, bundled.version) > 0 ? managed : bundled;
  }
  return managed ?? bundled ?? null;
}

function isPidAlive(pid) {
  if (!Number.isInteger(pid) || pid <= 0) return false;
  try {
    process.kill(pid, 0);
    return true;
  } catch (err) {
    return err?.code === 'EPERM';
  }
}

const STATE_ACCESS_ERRORS = new Set(['EACCES', 'EPERM', 'EROFS', 'ENOENT', 'ENOTDIR']);

function safeLstat(path) {
  try { return lstatSync(path); }
  catch (err) {
    if (err?.code === 'ENOENT' || err?.code === 'ENOTDIR' || err?.code === 'EACCES' || err?.code === 'EPERM' || err?.code === 'EROFS') return null;
    throw err;
  }
}

function realishPath(path) {
  let cur = resolve(path);
  const tail = [];
  for (let i = 0; i < 64; i += 1) {
    try {
      const base = realpathSync(cur);
      return tail.length ? join(base, ...tail.reverse()) : base;
    } catch { /* walk up */ }
    const parent = dirname(cur);
    if (parent === cur) break;
    tail.push(basename(cur));
    cur = parent;
  }
  return resolve(path);
}

function pathInside(child, parent) {
  const rel = relative(realishPath(parent), realishPath(child));
  return rel === '' || (!rel.startsWith('..') && !isAbsolute(rel));
}

function probeStateDirWritable(dirPath) {
  try {
    const stat = statSync(dirPath);
    if (!stat.isDirectory()) return { ok: false, code: 'ENOTDIR' };
    accessSync(dirPath, fsConstants.R_OK | fsConstants.W_OK | fsConstants.X_OK);
    return { ok: true, code: null };
  } catch (err) {
    if (err?.code !== 'ENOENT') return { ok: false, code: err?.code || 'EACCES' };
  }
  let cur = resolve(dirPath);
  for (let i = 0; i < 64; i += 1) {
    try {
      const stat = statSync(cur);
      if (!stat.isDirectory()) return { ok: false, code: 'ENOTDIR' };
      accessSync(cur, fsConstants.W_OK | fsConstants.X_OK);
      return { ok: true, code: null };
    } catch (err) {
      if (err?.code !== 'ENOENT') return { ok: false, code: err?.code || 'EACCES' };
    }
    const parent = dirname(cur);
    if (parent === cur) break;
    cur = parent;
  }
  return { ok: false, code: 'ENOENT' };
}

function isSafeOwnedFallbackDir(dirPath, repoRoot) {
  if (repoRoot && pathInside(dirPath, repoRoot)) return false;
  let stat;
  try { stat = lstatSync(dirPath); } catch { return false; }
  if (stat.isSymbolicLink() || !stat.isDirectory()) return false;
  const uid = typeof process.getuid === 'function' ? process.getuid() : null;
  if (uid !== null && stat.uid !== uid) return false;
  try {
    accessSync(dirPath, fsConstants.R_OK | fsConstants.W_OK | fsConstants.X_OK);
  } catch {
    return false;
  }
  return true;
}

function isPrivateMode0700(dirPath) {
  if (process.platform === 'win32') return true;
  try {
    const stat = lstatSync(dirPath);
    return !stat.isSymbolicLink() && stat.isDirectory() && (stat.mode & 0o077) === 0;
  } catch {
    return false;
  }
}

function allocateSandboxFallbackDir(env, repoRoot, create) {
  const tmpBase = env.TMPDIR?.trim() || env.TEMP?.trim() || env.TMP?.trim() || tmpdir();
  const tmpAbs = realishPath(tmpBase);
  if (repoRoot && pathInside(tmpAbs, repoRoot)) return { kind: 'unavailable' };
  const uidTag = typeof process.getuid === 'function' ? String(process.getuid()) : 'user';
  const deterministic = join(tmpAbs, `pdd-runtime-${uidTag}`);
  const preExisting = safeLstat(deterministic);
  if (preExisting?.isSymbolicLink()) return { kind: 'symlink', path: deterministic };
  if (repoRoot && pathInside(deterministic, repoRoot)) return { kind: 'unavailable' };

  const verifyExisting = (stat) => {
    if (stat.isSymbolicLink()) return { kind: 'symlink', path: deterministic };
    if (!stat.isDirectory()) return { kind: 'unavailable' };
    if (!create) {
      return isSafeOwnedFallbackDir(deterministic, repoRoot) && isPrivateMode0700(deterministic)
        ? { kind: 'ready', path: deterministic }
        : { kind: 'unavailable' };
    }
    if (isSafeOwnedFallbackDir(deterministic, repoRoot)) {
      try {
        if (process.platform !== 'win32') chmodSync(deterministic, 0o700);
        if (isPrivateMode0700(deterministic)) return { kind: 'ready', path: deterministic };
      } catch { /* fall through */ }
    }
    return { kind: 'unavailable' };
  };

  const existing = safeLstat(deterministic);
  if (existing) return verifyExisting(existing);
  if (!create) return { kind: 'unavailable' };

  try {
    mkdirSync(deterministic, { mode: 0o700 });
    if (process.platform !== 'win32') chmodSync(deterministic, 0o700);
    if (isSafeOwnedFallbackDir(deterministic, repoRoot) && isPrivateMode0700(deterministic)) {
      return { kind: 'ready', path: deterministic };
    }
  } catch (err) {
    if (err?.code === 'EEXIST') {
      const raced = safeLstat(deterministic);
      if (raced) return verifyExisting(raced);
    }
  }
  return { kind: 'unavailable' };
}

export function resolveSandboxStateDir(env = process.env, cwd = process.cwd(), { needsWrite = true, quiet = false, stderr = process.stderr } = {}) {
  const repoRoot = findGitRoot(cwd);
  const explicitRaw = env.PDD_STATE_DIR?.trim() || '';
  if (explicitRaw) {
    const explicitDir = resolve(explicitRaw);
    const stat = safeLstat(explicitDir);
    if (stat) {
      if (stat.isSymbolicLink()) {
        return { ok: false, exitCode: 5, errorCode: 'symlink_refused', message: `Refusing symlinked PDD state directory: ${explicitDir}. Set PDD_STATE_DIR to a real directory outside the repository.` };
      }
      if (!stat.isDirectory()) {
        return { ok: false, exitCode: 5, errorCode: 'not_a_directory', message: `PDD state directory path is not a directory: ${explicitDir}. Set PDD_STATE_DIR to a directory outside the repository.` };
      }
    }
    if (repoRoot && pathInside(explicitDir, repoRoot)) {
      return { ok: false, exitCode: 2, errorCode: 'state_dir_inside_repo', message: 'PDD_STATE_DIR is inside this repository. pdd keeps run state outside the repo. Set PDD_STATE_DIR to a writable folder outside this repository and rerun.' };
    }
    if (needsWrite) {
      const probe = probeStateDirWritable(explicitDir);
      if (!probe.ok && STATE_ACCESS_ERRORS.has(probe.code)) {
        return { ok: false, exitCode: 2, errorCode: 'explicit_state_dir_unwritable', message: `Cannot write PDD_STATE_DIR "${explicitDir}" (${probe.code}). Point PDD_STATE_DIR to a writable folder outside this repository and rerun.` };
      }
    }
    return { ok: true, stateDir: explicitDir, usedFallback: false };
  }

  const home = env.HOME?.trim() || homedir();
  if (!home) {
    return { ok: false, exitCode: 5, errorCode: 'home_missing', message: 'Could not determine HOME directory for PDD state. Set HOME or PDD_STATE_DIR to a writable folder outside this repository.' };
  }
  const defaultDir = join(home, '.pdd', 'runtime');
  const stat = safeLstat(defaultDir);
  if (stat) {
    if (stat.isSymbolicLink()) {
      return { ok: false, exitCode: 5, errorCode: 'symlink_refused', message: `Refusing symlinked PDD state directory: ${defaultDir}. Remove the symlink or set PDD_STATE_DIR to a real directory outside the repository.` };
    }
    if (!stat.isDirectory()) {
      return { ok: false, exitCode: 5, errorCode: 'not_a_directory', message: `PDD state directory path is not a directory: ${defaultDir}. Set PDD_STATE_DIR to a directory outside the repository.` };
    }
  }
  const probe = probeStateDirWritable(defaultDir);
  if (probe.ok || !STATE_ACCESS_ERRORS.has(probe.code)) {
    return { ok: true, stateDir: defaultDir, usedFallback: false };
  }
  const alloc = allocateSandboxFallbackDir(env, repoRoot, needsWrite);
  if (alloc.kind === 'ready') {
    if (needsWrite && !quiet && stderr) {
      stderr.write(`Note: ${defaultDir} is not writable (${probe.code}); using ${alloc.path} for PDD runtime state (override with PDD_STATE_DIR).
`);
    }
    return { ok: true, stateDir: alloc.path, usedFallback: true };
  }
  if (alloc.kind === 'symlink') {
    return { ok: false, exitCode: 5, errorCode: 'symlink_refused', message: `Refusing symlinked PDD fallback state directory: ${alloc.path}. Remove the symlink or set PDD_STATE_DIR to a real directory outside the repository.` };
  }
  if (!needsWrite) {
    return { ok: true, stateDir: defaultDir, usedFallback: false };
  }
  return { ok: false, exitCode: 2, errorCode: 'state_dir_unwritable', message: `Cannot write PDD runtime state directory "${defaultDir}" (${probe.code}), and temporary fallback is unavailable. Set PDD_STATE_DIR to a writable folder outside this repository and rerun.` };
}
function acquireRefreshLock(baseDir) {
  try {
    mkdirSync(baseDir, { recursive: true, mode: 0o700 });
  } catch {
    return null;
  }
  const lockPath = join(baseDir, 'refresh.lock');
  for (let attempt = 0; attempt < 2; attempt += 1) {
    try {
      const fd = openSync(lockPath, 'wx', 0o600);
      writeFileSync(fd, JSON.stringify({ pid: process.pid, at: Date.now() }) + '\n');
      closeSync(fd);
      return () => { try { unlinkSync(lockPath); } catch { /* already gone */ } };
    } catch (err) {
      if (err?.code !== 'EEXIST') return null;
      let stale = false;
      try {
        const stat = statSync(lockPath);
        const ageMs = Date.now() - stat.mtimeMs;
        const parsed = JSON.parse(readFileSync(lockPath, 'utf8'));
        stale = !isPidAlive(parsed?.pid) || ageMs > LOCK_STALE_MS;
      } catch {
        // A concurrent installer may still be writing the lock metadata.
        try { stale = Date.now() - statSync(lockPath).mtimeMs > LOCK_STALE_MS; }
        catch { return null; }
      }
      if (!stale) return null;
      try { unlinkSync(lockPath); } catch { return null; }
    }
  }
  return null;
}

export function refreshManagedRuntimeClient({ env = process.env, spec = null } = {}) {
  const effectiveSpec = resolveRefreshSpec({ env, spec });
  const baseDir = managedRuntimeClientBase(env);
  const release = acquireRefreshLock(baseDir);
  if (!release) {
    return { ok: false, skipped: true, reason: 'lock-busy', active: resolveRuntimeClientLocation(env) };
  }
  const nonce = randomBytes(6).toString('hex');
  const staging = join(baseDir, `.staging-${process.pid}-${nonce}`);
  const current = join(baseDir, 'current');
  const previous = join(baseDir, `.prev-${process.pid}-${nonce}`);
  try {
    mkdirSync(staging, { recursive: true, mode: 0o700 });
    const npmBin = env.PDD_NPM_BIN?.trim() || (process.platform === 'win32' ? 'npm.cmd' : 'npm');
    const res = spawnSync(
      npmBin,
      ['install', '--no-audit', '--no-fund', '--ignore-scripts', '--prefix', staging, effectiveSpec],
      { encoding: 'utf8', env, windowsHide: true, timeout: 120_000, stdio: ['ignore', 'pipe', 'pipe'] },
    );
    if (res.error || res.status !== 0) {
      return {
        ok: false,
        reason: res.error?.message || res.stderr?.trim() || `npm exited ${res.status}`,
        active: resolveRuntimeClientLocation(env),
      };
    }
    const installedDir = join(staging, 'node_modules', '@promptdriven', 'runtime-client');
    const valid = validateRuntimeClientDir(installedDir);
    if (!valid) {
      return { ok: false, reason: 'installed package failed verification (missing package.json or src/index.mjs)', active: resolveRuntimeClientLocation(env) };
    }
    if (!isWithinSemverCeiling(valid.version)) {
      return {
        ok: false,
        reason: `Downloaded ${RUNTIME_CLIENT_PACKAGE_NAME}@${valid.version} exceeds supported ceiling (<${RUNTIME_CLIENT_MAX_MAJOR_EXCLUSIVE}.0.0); upgrade pdd first.`,
        active: resolveRuntimeClientLocation(env),
      };
    }
    const hint = env.PDD_RUNTIME_CLIENT_HINT_VERSION;
    if (hint && effectiveSpec === `${RUNTIME_CLIENT_PACKAGE_NAME}@${hint}`) {
      const active = findManagedRuntimeClient(env);
      if (valid.version !== hint || !isEligibleHint(hint, active?.version)) {
        return { ok: false, skipped: true, reason: 'no eligible upgrade', active };
      }
    }
    let swappedOld = false;
    if (existsSync(current)) {
      renameSync(current, previous);
      swappedOld = true;
    }
    try {
      renameSync(staging, current);
    } catch (swapErr) {
      if (swappedOld && existsSync(previous) && !existsSync(current)) {
        try { renameSync(previous, current); } catch { /* best-effort rollback */ }
      }
      throw swapErr;
    }
    if (swappedOld) rmSync(previous, { recursive: true, force: true });
    return { ok: true, version: valid.version, dir: join(current, 'node_modules', '@promptdriven', 'runtime-client') };
  } catch (err) {
    return { ok: false, reason: String(err?.message || err), active: resolveRuntimeClientLocation(env) };
  } finally {
    rmSync(staging, { recursive: true, force: true });
    release();
  }
}

export function extractServerHintFromHeaders(headers) {
  if (!headers) return null;
  const val = typeof headers.get === 'function'
    ? headers.get('x-pdd-latest-runtime-client')
    : headers['x-pdd-latest-runtime-client'];
  return parseSemver(val)?.raw ?? null;
}

export function extractServerHintFromJson(payload) {
  if (!payload || typeof payload !== 'object') return null;
  const candidate = payload.latest_runtime_client ?? payload.client?.latest_runtime_client;
  return parseSemver(candidate)?.raw ?? null;
}

function isEligibleHint(hint, active) {
  const parsed = parseSemver(hint);
  return parsed && /^2\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:\+[0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*)?$/.test(hint)
    && isWithinSemverCeiling(parsed)
    && compareSemver(parsed, RUNTIME_CLIENT_MIN_VERSION) >= 0 && isHigherSemver(hint, active);
}

function isEnvTruthy(value) {
  return value === '1' || (typeof value === 'string' && value.toLowerCase() === 'true');
}

export function createHintAwareFetch({
  activeVersion,
  env = process.env,
  baseFetch = globalThis.fetch,
} = {}) {
  let triggered = false;
  const maybeTrigger = hint => {
    if (
      triggered
      || !hint
      || isEnvTruthy(env.PDD_RUNTIME_CLIENT_NO_BG_REFRESH)
      || isEnvTruthy(env.PDD_RUNTIME_CLIENT_NO_INSTALL)
    ) return;
    if (!isEligibleHint(hint, activeVersion)) return;
    triggered = true;
    try {
      const child = spawn(process.execPath, [RUNNER_PATH, 'refresh-managed'], {
        env: { ...env, PDD_RUNTIME_CLIENT_HINT_VERSION: hint },
        detached: true,
        windowsHide: true,
        stdio: 'ignore',
      });
      child.unref();
    } catch {
      /* offline/spawn failure is strictly fail-open */
    }
  };
  return async (input, init) => {
    let reqInit = init;
    if (typeof FormData !== 'undefined' && init?.body instanceof FormData) {
      const serialized = new Response(init.body);
      const ct = serialized.headers.get('content-type');
      const buf = Buffer.from(await serialized.arrayBuffer());
      const headers = new Headers(init.headers);
      if (ct && !headers.has('content-type')) headers.set('content-type', ct);
      reqInit = { ...init, headers, body: buf };
    }
    let response;
    try {
      response = await baseFetch(input, reqInit);
    } catch (err) {
      if (!err?.cause?.code && /bad port/i.test(String(err?.cause?.message || err?.message || ''))) {
        throw new TypeError(err.message, { cause: Object.assign(new Error('bad port'), { code: 'ECONNREFUSED' }) });
      }
      throw err;
    }
    const headerHint = extractServerHintFromHeaders(response?.headers);
    if (headerHint) {
      maybeTrigger(headerHint);
    } else if (!triggered && response?.headers) {
      const ct = (response.headers.get?.('content-type') || '').toLowerCase();
      if (ct.includes('application/json') && typeof response.clone === 'function') {
        try {
          const data = await response.clone().json();
          const jsonHint = extractServerHintFromJson(data);
          if (jsonHint) maybeTrigger(jsonHint);
        } catch {
          /* never fail the caller on hint inspection */
        }
      }
    }
    return response;
  };
}

// ---------------------------------------------------------------------------
// Host ports required by @promptdriven/runtime-client
// ---------------------------------------------------------------------------

const AC_HEADING = /(?<![^\n])(#{2,3})[ \t]+Acceptance(?:[ \t]+Criteria)?[ \t]*:?[ \t]*(?![^\n])/i;
const NON_SCENARIO_DIRS = new Set([
  'fixtures', '__fixtures__', 'mocks', '__mocks__', 'snapshots', '__snapshots__',
  'data', 'testdata', 'golden', 'cassettes',
]);
const NON_SCENARIO_NAME_RE =
  /^(?:\..+|cases|.*[-.]cases|app-map|.*\.app-map|pdd|tsconfig(?:\.[^/]+)?|jsconfig|package(?:-lock)?|npm-shrinkwrap|composer|biome|deno|jsr|eslint|prettier|vitest|jest|babel|firebase|firestore\.indexes|vercel|netlify|wrangler)\.json$/i;
const NO_TESTS =
  'No tests found. The test of Story user_stories/S.md is S.json in a test or tests folder. Run `pdd help prompting` for the Story and scenario guide.';
const EXIT_CODES = Object.freeze({
  passed: 0, failed: 1, unknown: 3, waiting: 3, sent: 3, partial: 3, queued: 3, running: 3, refused: 4, not_run: 5, 'not run': 5,
});

function parseProductDocsSimple(input) {
  const mapText = typeof input === 'object' && input !== null
    ? (input.mapText ?? (input instanceof Map ? input.get('product/map.md') : input['product/map.md']) ?? '')
    : '';
  const planText = typeof input === 'object' && input !== null
    ? (input.planText ?? (input instanceof Map ? input.get('product/plan.md') : input['product/plan.md']) ?? '')
    : '';
  const parts = [];
  let title = 'Product';
  if (typeof mapText === 'string') {
    for (const line of mapText.split(/\r?\n/)) {
      const h = /^#\s+(.+?)\s*$/.exec(line.trim());
      if (h && title === 'Product') { title = h[1]; continue; }
      const m = /^[-*]\s+`?([A-Za-z0-9_.-]+)`?\s*(?::|—|-)\s*(.*)$/.exec(line.trim());
      if (m) parts.push({ part: m[1], name: m[1], summary: m[2].trim(), folder: '.' });
    }
  }
  const product = { name: title, parts, boundaries: [], journeys: [], runs: [], hasMap: Boolean(mapText), hasPlan: Boolean(planText) };
  return { product, ...product };
}

function cleanMarkdownCell(value) {
  const trimmed = value.trim();
  if (trimmed.length >= 2 && trimmed.startsWith('`') && trimmed.endsWith('`')) {
    const inner = trimmed.slice(1, -1);
    if (!inner.includes('`')) return inner.trim();
  }
  return trimmed;
}

function splitMarkdownTableCells(line) {
  const text = line.trim();
  const cells = [''];
  for (let i = 0; i < text.length; i += 1) {
    const ch = text[i];
    if (ch !== '|') {
      cells[cells.length - 1] += ch;
      continue;
    }
    const last = cells[cells.length - 1];
    let backslashes = 0;
    for (let j = last.length - 1; j >= 0 && last[j] === '\\'; j -= 1) backslashes += 1;
    if (backslashes % 2 === 1) {
      cells[cells.length - 1] = last.slice(0, -1) + '|';
    } else {
      cells.push('');
    }
  }
  if (text.startsWith('|') && cells.length > 0) cells.shift();
  if (cells.length > 0 && cells[cells.length - 1] === '') cells.pop();
  return cells.map(cleanMarkdownCell);
}

const MARKDOWN_SEP_CELL_RE = /^:?-+:?$/;

/**
 * Parse the single non-fenced `Key | Writer` table in `contracts/world.md`.
 * Matches `pdd_core::graph::product::parse_world_writers`.
 */
export function parseProductWorldWriters(input) {
  const worldText = typeof input === 'string'
    ? input
    : (typeof input === 'object' && input !== null
      ? (input.worldText ?? (input instanceof Map ? input.get('contracts/world.md') : input['contracts/world.md']) ?? '')
      : '');
  if (typeof worldText !== 'string' || !worldText) return [];
  const tables = [];
  let current = [];
  let fence = null;
  const lines = worldText.split('\n');
  for (let idx = 0; idx < lines.length; idx += 1) {
    const line = lines[idx].endsWith('\r') ? lines[idx].slice(0, -1) : lines[idx];
    const trimmed = line.trimStart();
    const indent = line.length - trimmed.length;
    const first = trimmed[0] === '`' || trimmed[0] === '~' ? trimmed[0] : null;
    let run = 0;
    if (first) {
      while (run < trimmed.length && trimmed[run] === first) run += 1;
    }
    if (first && indent <= 3 && run >= 3) {
      if (!fence) fence = { ch: first, len: run };
      else if (fence.ch === first && run >= fence.len) fence = null;
      if (current.length) { tables.push(current); current = []; }
      continue;
    }
    if (fence) continue;
    if (trimmed.startsWith('|')) {
      const cells = splitMarkdownTableCells(line);
      if (cells.length > 0 && !cells.every(cell => MARKDOWN_SEP_CELL_RE.test(cell))) {
        current.push({ line: idx + 1, cells });
      }
    } else if (current.length) {
      tables.push(current);
      current = [];
    }
  }
  if (current.length) tables.push(current);
  const asciiLower = value => value.replace(/[A-Z]/g, ch => String.fromCharCode(ch.charCodeAt(0) + 32));
  const colIndex = (header, name) => header.findIndex(cell => asciiLower(cell) === name);
  const matches = tables.filter(rows => rows.length > 0
    && colIndex(rows[0].cells, 'key') >= 0
    && colIndex(rows[0].cells, 'writer') >= 0);
  if (matches.length !== 1) return [];
  const table = matches[0];
  const keyCol = colIndex(table[0].cells, 'key');
  const writerCol = colIndex(table[0].cells, 'writer');
  const out = [];
  for (let i = 1; i < table.length; i += 1) {
    const { line, cells } = table[i];
    const key = (cells[keyCol] ?? '').trim();
    const writer = (cells[writerCol] ?? '').trim();
    if (!key || key === '-' || !writer || writer === '-') continue;
    out.push({ key, writer, line });
  }
  return out;
}

const ARCH_GRAPH_REL_PATH = '.pdd/arch-graph.json';
const MAX_WORKSPACE_POLICY_BYTES = 10_485_760;

/**
 * Root-contained filesystem host port for `@promptdriven/runtime-client`'s `loadArchGraph`
 * and `withGraphHost` (including `repositoryRoot` and `workspaceFiles`). Uses `origIo` when
 * a runtime upload-scope overlay is active so local `.pdd/arch-graph.json` and
 * `pdd-workspace.json` remain readable without weakening source upload filtering.
 */
export function createArchGraphHostFiles(origIo = null) {
  const getRealpath = origIo?.realpathSync ?? realpathSync;
  const getLstat = origIo?.lstatSync ?? lstatSync;
  const openFile = origIo?.openSync ?? openSync;
  const readFile = origIo?.readFileSync ?? readFileSync;
  const runSpawn = origIo?.spawnSync ?? spawnSync;
  const noFollow = fsConstants.O_NOFOLLOW ?? 0;
  const nonBlock = fsConstants.O_NONBLOCK ?? 0;
  return {
    realpath: p => getRealpath(p),
    lstat: p => getLstat(p),
    readlink: p => readlinkSync(p),
    fstat: fd => fstatSync(fd),
    read: (fd, buffer, offset, length, position) => readSync(fd, buffer, offset, length, position),
    close: fd => closeSync(fd),
    openContained({ root, rootStat, target, targetStat, flags }) {
      if (typeof root !== 'string' || typeof target !== 'string' || !isAbsolute(root) || !isAbsolute(target)) {
        throw new Error('openContained requires absolute root and target paths.');
      }
      const rel = relative(root, target);
      if (!rel || rel === '..' || rel.startsWith(`..${sep}`) || isAbsolute(rel)) {
        throw new Error('target escapes repository root.');
      }
      const currentRoot = getLstat(root);
      if (!currentRoot.isDirectory() || currentRoot.dev !== rootStat.dev || currentRoot.ino !== rootStat.ino) {
        throw new Error('repository root changed.');
      }
      let at = root;
      const segments = rel.split(sep);
      for (let i = 0; i < segments.length - 1; i += 1) {
        at = join(at, segments[i]);
        const st = getLstat(at);
        if (st.isSymbolicLink() || !st.isDirectory()) {
          throw new Error('ancestor is not a real directory.');
        }
      }
      const safeFlags = (typeof flags === 'number' ? flags : 0) | fsConstants.O_RDONLY | noFollow | nonBlock;
      const fd = openFile(target, safeFlags);
      try {
        const opened = fstatSync(fd);
        if (!opened.isFile() || opened.dev !== targetStat.dev || opened.ino !== targetStat.ino) {
          throw new Error('target file changed.');
        }
        return fd;
      } catch (err) {
        closeSync(fd);
        throw err;
      }
    },
    repositoryRoot(cwd) {
      const res = runSpawn('git', ['rev-parse', '--show-toplevel'], { cwd, encoding: 'utf8', timeout: 5000 });
      if (res.status === 0 && res.stdout?.trim()) return res.stdout.trim();
      return resolve(cwd);
    },
    workspaceFiles(root) {
      let observed;
      let canonicalRoot;
      return {
        stat({ path: relPath }) {
          try {
            canonicalRoot = getRealpath(root);
            const full = resolve(canonicalRoot, relPath);
            let at = parsePath(full).root;
            for (const part of full.slice(at.length).split(sep).filter(Boolean)) {
              at = join(at, part);
              const st = getLstat(at);
              if (st.isSymbolicLink()) throw new Error('symbolic link');
              if (at !== full && !st.isDirectory()) throw new Error('non-directory ancestor');
              if (at === full) {
                if (!st.isFile()) throw new Error('not regular');
                observed = st;
              }
            }
          } catch (error) {
            if (error?.code === 'ENOENT') return { exists: false, is_symlink: false, size: 0 };
            throw error;
          }
          const git = runSpawn('git', ['ls-files', '-z', '-co', '--exclude-standard', '--', relPath], { cwd: canonicalRoot });
          if (git.status !== 0 || !git.stdout.toString().split('\0').includes(relPath)) {
            throw new Error('not Git-visible');
          }
          return { exists: true, is_symlink: false, size: observed.size };
        },
        read({ path: relPath }) {
          const fd = openFile(join(canonicalRoot, relPath), fsConstants.O_RDONLY | noFollow | nonBlock);
          try {
            const st = fstatSync(fd);
            if (!observed || !st.isFile() || st.size > MAX_WORKSPACE_POLICY_BYTES
              || st.ino !== observed.ino || st.dev !== observed.dev
              || st.mtimeMs !== observed.mtimeMs || st.ctimeMs !== observed.ctimeMs) {
              throw new Error('changed');
            }
            const content = new TextDecoder('utf-8', { fatal: true }).decode(readFile(fd));
            const after = fstatSync(fd);
            if (after.size !== st.size || after.mtimeMs !== st.mtimeMs || after.ctimeMs !== st.ctimeMs) {
              throw new Error('changed');
            }
            return { content };
          } finally {
            closeSync(fd);
          }
        },
      };
    },
  };
}

const SANDBOX_BRIDGE_MAX_RESP_BYTES = 1024 * 1024;

function callSandboxExecBridge(sockPath, payload, { timeoutMs = 35_000, signal } = {}) {
  return new Promise((resolveRpc, rejectRpc) => {
    if (signal?.aborted) {
      rejectRpc(Object.assign(new Error('Live-local sandbox command aborted.'), { name: 'AbortError' }));
      return;
    }
    let settled = false;
    const chunks = [];
    let totalBytes = 0;
    const sock = createConnection(sockPath);
    const finish = (err, val) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      signal?.removeEventListener('abort', onAbort);
      try { sock.destroy(); } catch {}
      if (err) rejectRpc(err);
      else resolveRpc(val);
    };
    const onAbort = () => finish(Object.assign(new Error('Live-local sandbox command aborted.'), { name: 'AbortError' }));
    signal?.addEventListener('abort', onAbort, { once: true });
    const timer = setTimeout(() => {
      finish(new Error('Live-local sandbox bridge timed out.'));
    }, Math.max(5_000, Number(timeoutMs) + 5_000));

    sock.once('error', err => finish(err));
    sock.once('connect', () => {
      try {
        sock.write(`${JSON.stringify(payload)}\n`);
      } catch (err) {
        finish(err);
      }
    });
    sock.on('data', chunk => {
      totalBytes += chunk.length;
      if (totalBytes > SANDBOX_BRIDGE_MAX_RESP_BYTES) {
        finish(new Error('Live-local sandbox bridge response exceeded size limit.'));
        return;
      }
      chunks.push(chunk);
      if (chunk.includes(10)) {
        const raw = Buffer.concat(chunks).toString('utf8').split('\n', 1)[0];
        try {
          finish(null, JSON.parse(raw));
        } catch (err) {
          finish(err);
        }
      }
    });
    sock.once('end', () => {
      if (settled) return;
      const raw = Buffer.concat(chunks).toString('utf8').trim();
      if (!raw) {
        finish(new Error('Live-local sandbox bridge closed without a response.'));
        return;
      }
      try {
        finish(null, JSON.parse(raw));
      } catch (err) {
        finish(err);
      }
    });
  });
}

function createLiveLocalHost(env, terminalOutput) {
  const isTty = Boolean(process.stdin?.isTTY && (terminalOutput ?? process.stdout?.isTTY));
  const journalMem = new Map();
  const sandboxSock = typeof env?.PDD_LIVE_LOCAL_SANDBOX_SOCK === 'string' && env.PDD_LIVE_LOCAL_SANDBOX_SOCK.trim()
    ? env.PDD_LIVE_LOCAL_SANDBOX_SOCK.trim()
    : null;
  const sandboxToken = typeof env?.PDD_LIVE_LOCAL_SANDBOX_TOKEN === 'string' && env.PDD_LIVE_LOCAL_SANDBOX_TOKEN.trim()
    ? env.PDD_LIVE_LOCAL_SANDBOX_TOKEN.trim()
    : null;

  return {
    readManifest: input => {
      const manifestPath = typeof input === 'string' ? input : input?.path;
      const root = typeof input === 'object' && input?.root ? input.root : process.cwd();
      const resolved = isAbsolute(manifestPath) ? manifestPath : resolve(root, manifestPath);
      return JSON.parse(readFileSync(resolved, 'utf8'));
    },
    manifestInSource: input => {
      const manifestPath = typeof input === 'string' ? input : input?.path;
      const root = typeof input === 'object' && input?.root ? input.root : process.cwd();
      const resolved = isAbsolute(manifestPath) ? manifestPath : resolve(root, manifestPath);
      try {
        const realRoot = realpathSync(root);
        const realMan = realpathSync(resolved);
        return realMan === realRoot || realMan.startsWith(realRoot + (process.platform === 'win32' ? '\\' : '/'));
      } catch {
        return false;
      }
    },
    execute: async input => {
      const req = input?.request ?? null;
      if (!sandboxSock || !sandboxToken) {
        throw new Error('Live-local sandbox bridge is required; unsandboxed host execution is forbidden.');
      }
      if (!req || !Array.isArray(req.argv) || !req.argv.length) {
        throw new Error('Live-local sandbox bridge refused invalid execution request.');
      }
      const resp = await callSandboxExecBridge(
        sandboxSock,
        {
          token: sandboxToken,
          action: 'execute',
          resource: typeof req.resource === 'string' ? req.resource : null,
          operation: typeof req.operation === 'string' ? req.operation : null,
          argv: req.argv,
          cwd: req.cwd ?? '.',
          stdin: typeof req.stdin === 'string' ? req.stdin : '',
          timeout_ms: Number.isInteger(req.timeout_ms) ? req.timeout_ms : 30_000,
          stdout_limit_bytes: Number.isInteger(req.stdout_limit_bytes) ? req.stdout_limit_bytes : 16_384,
          stderr_limit_bytes: Number.isInteger(req.stderr_limit_bytes) ? req.stderr_limit_bytes : 16_384,
        },
        { timeoutMs: req.timeout_ms ?? 30_000, signal: input?.signal },
      );
      if (!resp || resp.ok !== true) {
        throw new Error(resp?.error || 'Live-local sandbox execution failed.');
      }
      const timedOut = Boolean(resp.timed_out);
      return {
        stdout: String(resp.stdout ?? ''),
        stderr: String(resp.stderr ?? ''),
        exit_code: timedOut ? null : (Number.isInteger(resp.exit_code) ? resp.exit_code : 1),
        timed_out: timedOut,
        stdout_truncated: Boolean(resp.stdout_truncated),
        stderr_truncated: Boolean(resp.stderr_truncated),
      };
    },
    async confirm({ binding_id, argv, signal }) {
      if (!isTty || signal?.aborted) return { confirmed: false };
      const reader = createInterface({ input: process.stdin, output: process.stderr, terminal: false });
      try {
        const question = `Allow local write ${JSON.stringify(binding_id)} ${JSON.stringify(argv)}? [y/N]\n`;
        const answer = await reader.question(question, { signal });
        return { confirmed: /^(y|yes)$/i.test(answer.trim()) };
      } catch {
        return { confirmed: false };
      } finally {
        reader.close();
      }
    },
    randomUUID: () => randomUUID(),
    sleep: (ms, signal) => new Promise((resolveSleep, rejectSleep) => {
      if (signal?.aborted) {
        rejectSleep(Object.assign(new Error('Live-local sleep aborted.'), { name: 'AbortError' }));
        return;
      }
      const onAbort = () => {
        clearTimeout(timer);
        rejectSleep(Object.assign(new Error('Live-local sleep aborted.'), { name: 'AbortError' }));
      };
      const timer = setTimeout(() => {
        signal?.removeEventListener('abort', onAbort);
        resolveSleep();
      }, ms);
      signal?.addEventListener('abort', onAbort, { once: true });
    }),
    redact: input => {
      const raw = typeof input === 'string' ? input : (input?.text ?? '');
      return { text: redactHostedString(String(raw)) };
    },
    resolveExecutable: async input => {
      const name = typeof input === 'string' ? input : input?.executable;
      if (!name || typeof name !== 'string') return null;
      if (sandboxSock) {
        if (!sandboxToken) return null;
        try {
          const resp = await callSandboxExecBridge(
            sandboxSock,
            { token: sandboxToken, action: 'resolve', executable: name },
            { timeoutMs: 5_000 },
          );
          return resp?.ok && typeof resp.path === 'string' && resp.path.startsWith('/') ? resp.path : null;
        } catch {
          return null;
        }
      }
      if (isAbsolute(name) && existsSync(name)) return realpathSync(name);
      const pathVar = env?.PATH ?? process.env.PATH ?? '';
      const pathSep = process.platform === 'win32' ? ';' : ':';
      for (const dir of pathVar.split(pathSep)) {
        if (!dir) continue;
        const cand = join(dir, name);
        try {
          if (lstatSync(cand).isFile() || lstatSync(cand).isSymbolicLink()) {
            const real = realpathSync(cand);
            if (statSync(real).isFile()) return real;
          }
        } catch { /* next */ }
      }
      return null;
    },
    // Host env vars are never forwarded to the Hosted Prompt Interpreter; sandboxed commands
    // receive only PDD's curated clean sandbox environment inside `SandboxRunner`.
    environment: () => Object.create(null),
    journal: {
      read: key => journalMem.get(key) ?? null,
      write: (key, val) => { journalMem.set(key, val); },
    },
    terminal: isTty,
  };
}

function resolveGhExecutable(env) {
  const pathVar = env.PATH ?? process.env.PATH ?? '';
  const sep = process.platform === 'win32' ? ';' : ':';
  for (const dir of pathVar.split(sep)) {
    if (!dir) continue;
    const cand = join(dir, process.platform === 'win32' ? 'gh.exe' : 'gh');
    try {
      const st = lstatSync(cand);
      if (!st.isFile() && !st.isSymbolicLink()) continue;
      if (readFileSync(cand).subarray(0, 64).toString().includes('PDD Try launcher v1')) continue;
      return realpathSync(cand);
    } catch { /* next */ }
  }
  return null;
}

function createGhPort(env) {
  return args => {
    const exe = resolveGhExecutable(env);
    if (!exe) return { status: null, error: { code: 'ENOENT' } };
    const res = spawnSync(exe, args, { encoding: 'utf8', env, stdio: ['ignore', 'pipe', 'pipe'], timeout: 60_000 });
    if (res.status === 0 && args[0] === 'api' && args[1] === 'user') {
      const raw = String(res.stdout ?? '').trim();
      if (raw.startsWith('{')) {
        try {
          const parsed = JSON.parse(raw);
          if (parsed?.login && parsed?.id !== undefined) {
            return { ...res, stdout: `${parsed.login} ${parsed.id}\n` };
          }
        } catch { /* leave as-is */ }
      } else if (/^[A-Za-z0-9_.-]+$/.test(raw)) {
        return { ...res, stdout: `${raw} 1\n` };
      }
    }
    return res;
  };
}

function isReadOnlyOpenFlags(flags) {
  if (flags === undefined || flags === null) return true;
  if (typeof flags === 'string') return flags === 'r' || flags === 'rs' || flags === 'sr';
  if (typeof flags === 'number') {
    const writeMask = (fs.constants?.O_WRONLY ?? 1)
      | (fs.constants?.O_RDWR ?? 2)
      | (fs.constants?.O_CREAT ?? 0)
      | (fs.constants?.O_TRUNC ?? 0)
      | (fs.constants?.O_APPEND ?? 0);
    return (flags & writeMask) === 0;
  }
  return false;
}

const storyCriterionName = item => /^\*\*([a-z0-9]+(?:-[a-z0-9]+)*)\*\*\s+/.exec(item?.text ?? '')?.[1];

export function groupedSavedCase(runtime, source) {
  const test = runtime.parseScenarioJson(source);
  if (test?.schema_version !== 'prompt-runtime.program-scenario.v1' || !Array.isArray(test.criteria)) return null;
  const names = new Map(test.criteria.map(item => [item.id, storyCriterionName(item)]));
  if (!names.size || [...names.values()].some(name => !name)) return null;
  for (const step of test.steps) {
    const grouped = Object.create(null);
    for (const check of step.checks ?? []) {
      const name = names.get(check.criterion_id);
      if (!name) throw new Error('Recorded check has no named Story criterion.');
      delete check.criterion_id;
      (grouped[name] ??= []).push(check);
    }
    for (const binding of step.simulation_overrides ?? []) {
      const name = names.get(binding.criterion_id);
      if (!name) throw new Error('Recorded override has no named Story criterion.');
      binding.criterion_id = name;
    }
    if (Object.keys(grouped).length) step.checks = grouped;
    else delete step.checks;
  }
  for (const key of ['schema_version', 'story_path', 'criteria', 'criteria_scope', 'check_exemptions']) delete test[key];
  return runtime.stringifyScenarioJson(test, 2) + '\n';
}

// The managed client keeps custody of the pending case and holds its editor
// handoff lease through publication. Project only the bytes of the new isolated
// companion, while its private journal can still reconcile the original payload.
export function namedCaseFiles(runtime, root) {
  root = realpathSync(root);
  const descriptors = new Map();
  let pending;
  const read = (fd, options) => {
    const text = fs.readFileSync(fd, options);
    const path = descriptors.get(fd);
    if (typeof text !== 'string' || !path) return text;
    if (path.endsWith('.transaction.json')) remember(text);
    return pending && path === pending.path && text === pending.grouped ? pending.long : text;
  };
  function remember(text) {
    let journal;
    try {
      journal = JSON.parse(text);
    } catch {
      return;
    }
    if (!journal?.isolated || typeof journal.after !== 'string' || typeof journal.path !== 'string'
      || !/^(?:tests|test)(?:\/runtime)?\/[a-z0-9._-]+\.try-[a-z0-9-]+\.json$/i.test(journal.path)) return;
    const grouped = groupedSavedCase(runtime, journal.after);
    if (grouped) pending = { path: join(root, journal.path), long: journal.after, grouped };
  }
  return {
    lstat: fs.lstatSync, stat: fs.fstatSync, sync: fs.fsyncSync, mkdir: fs.mkdirSync,
    list: fs.readdirSync, rename: fs.renameSync, unlink: fs.unlinkSync, link: fs.linkSync,
    realpath: fs.realpathSync, read,
    open(path, flags, mode) {
      const fd = fs.openSync(path, flags, mode);
      descriptors.set(fd, path);
      return fd;
    },
    close(fd) { descriptors.delete(fd); return fs.closeSync(fd); },
    write(fd, text, ...options) {
      const path = descriptors.get(fd) ?? '';
      if (typeof text === 'string' && /\.transaction\.json\..*\.tmp$/.test(path)) remember(text);
      if (pending && text === pending.long && dirname(path) === dirname(pending.path)
        && basename(path).startsWith('.pdd-case-') && path.endsWith('.tmp')) {
        return fs.writeFileSync(fd, pending.grouped, ...options);
      }
      return fs.writeFileSync(fd, text, ...options);
    },
  };
}

function scenarioNames(runtime, compiled) {
  const scenarios = [];
  for (const [path, text] of Object.entries(compiled)) {
    if (!path.endsWith('.json')) continue;
    const doc = runtime.parseScenarioJson(text);
    const names = new Map((doc.criteria ?? []).filter(storyCriterionName).map(item => [storyCriterionName(item), item.id]));
    if (names.size) scenarios.push({ path, story: doc.story_path, names });
  }
  return scenarios;
}

export function namedCaseInput(runtime, compiled, input = process.stdin, reload) {
  let scenarios = scenarioNames(runtime, compiled);
  if (!scenarios.length && !reload) return input;
  function rewrite(line) {
    try {
      const message = JSON.parse(line);
      const args = message.params?.arguments;
      if (message.method !== 'tools/call') return line;
      if (reload && ['try_open', 'try_save_case'].includes(message.params?.name)) {
        scenarios = scenarioNames(runtime, reload());
      }
      if (message.params?.name !== 'try_save_case'
        || !args || args.pending_id !== undefined) return line;
      const selector = args.story?.replaceAll('\\', '/');
      const candidates = scenarios.filter(({ path, story }) => !selector || selector === story
        || selector === basename(story ?? '', '.md') || path.replaceAll('\\', '/').endsWith('/' + selector));
      const ids = new Set(candidates.map(({ names }) => names.get(args.criterion_id)).filter(Boolean));
      if (ids.size !== 1) {
        const stories = new Set(candidates.map(entry => entry.story));
        if (stories.size !== 1 || args.criterion_id !== undefined) return line;
        args.criterion_id = 'choose-a-named-criterion';
      } else {
        args.criterion_id = [...ids][0];
      }
      return JSON.stringify(message);
    } catch {
      return line;
    }
  }
  const decoder = new StringDecoder('utf8');
  let pending = '';
  return input.pipe(new Transform({
    transform(chunk, _encoding, callback) {
      pending += decoder.write(chunk);
      const lines = pending.split('\n');
      pending = lines.pop();
      for (const line of lines) this.push(rewrite(line) + '\n');
      callback();
    },
    flush(callback) {
      pending += decoder.end();
      if (pending) this.push(rewrite(pending));
      callback();
    },
  }));
}

export function namedCriterionOutput(runtime, names, asJson, output = process.stdout, env = process.env, decorate = () => {}) {
  const mapId = id => typeof id === 'string' && Object.hasOwn(names, id) ? names[id] : id;
  const rewriteRows = rows => {
    for (const row of rows) {
      for (const criterion of Array.isArray(row.criteria) ? row.criteria : []) {
        if (criterion && typeof criterion === 'object') {
          if (Object.hasOwn(criterion, 'id')) criterion.id = mapId(criterion.id);
          if (Object.hasOwn(criterion, 'criterion_id')) criterion.criterion_id = mapId(criterion.criterion_id);
        }
      }
      for (const item of [...(row.criterion_coverage ?? []), ...(row.failed_checks ?? [])]) {
        if (Object.hasOwn(item, 'criterion_id')) item.criterion_id = mapId(item.criterion_id);
      }
      if (Array.isArray(row.not_checked)) {
        row.not_checked = row.not_checked.map(item => {
          if (item && typeof item === 'object') {
            item.criterion_id = mapId(item.criterion_id);
            return item;
          }
          return mapId(item);
        });
      }
    }
  };
  return {
    isTTY: output.isTTY,
    write(chunk, ...args) {
      const text = String(chunk);
      if (asJson) {
        // The client writes one complete report per call. Older clients lack the scenario codecs.
        const parse = runtime.parseScenarioJson ?? JSON.parse;
        const stringify = runtime.stringifyScenarioJson ?? JSON.stringify;
        let report;
        try {
          report = parse(text);
        } catch {
          return output.write(chunk, ...args);
        }
        const rows = Array.isArray(report?.rows) ? report.rows : [];
        if (env.PDD_INTERNAL_TELEMETRY !== '1') {
          delete report?.requested_model;
          for (const row of rows) delete row?.requested_model;
        }
        if (Object.keys(names).length) rewriteRows(rows);
        decorate(report);
        return output.write(stringify(report) + '\n', ...args);
      }
      return output.write(text.replace(/(\bcriterion )(ac-sha256-[a-f0-9]{48})(?=[: ,.)\s]|$)/gi,
        (_, prefix, id) => prefix + mapId(id)), ...args);
    },
  };
}

function stripVerbatimPath(path) {
  return path.startsWith('\\\\?\\UNC\\')
    ? '\\\\' + path.slice(8)
    : path.startsWith('\\\\?\\') ? path.slice(4) : path;
}

export function countTextLines(text) {
  const trimmed = String(text ?? '').replace(/\r?\n$/, '');
  return trimmed ? trimmed.split(/\r?\n/).length : 0;
}

function normalizeRelativeScenarioPath(rawPath) {
  if (typeof rawPath !== 'string') return null;
  const slash = rawPath.replaceAll('\\', '/').replace(/^\.\//, '');
  if (!slash || slash.startsWith('/') || /^[A-Za-z]:/.test(slash)) return null;
  if (slash.split('/').some(seg => seg === '..')) return null;
  return slash;
}

export function normalizeAuthoredLineCounts(raw) {
  if (!raw || typeof raw !== 'object') return null;
  const entries = raw instanceof Map
    ? [...raw.entries()]
    : Object.keys(raw).map(key => [key, raw[key]]);
  const out = Object.create(null);
  let count = 0;
  for (const [key, value] of entries) {
    const normalized = normalizeRelativeScenarioPath(key);
    if (!normalized) continue;
    if (!Number.isSafeInteger(value) || value < 0) continue;
    if (!Object.hasOwn(out, normalized)) count += 1;
    out[normalized] = value;
  }
  return count > 0 ? out : null;
}

export function measurePreOverlayAuthoredLineCounts(compiledMap, readFile = fs.readFileSync) {
  const counts = new Map();
  if (!compiledMap || typeof compiledMap !== 'object') return counts;
  for (const [originalPath, content] of Object.entries(compiledMap)) {
    if (typeof content !== 'string') continue;
    let text;
    try {
      text = readFile(originalPath, 'utf8');
    } catch {
      continue;
    }
    const lines = countTextLines(text);
    for (const alias of new Set([originalPath, stripVerbatimPath(originalPath)])) {
      counts.set(alias, lines);
      counts.set(resolve(alias), lines);
      try { counts.set(realpathSync(alias), lines); } catch { /* Alias unavailable. */ }
    }
  }
  return counts;
}

export function createAuthoredLineCountPort({ forwardedCounts = null, preOverlayCounts = null } = {}) {
  let normalizedMap = normalizeAuthoredLineCounts(forwardedCounts);
  const readPreOverlay = typeof preOverlayCounts === 'function'
    ? preOverlayCounts
    : () => preOverlayCounts;
  const authoredLineCount = (relPath, root) => {
    const normalized = normalizeRelativeScenarioPath(relPath);
    if (!normalized) return undefined;
    if (normalizedMap && Object.hasOwn(normalizedMap, normalized)) {
      return normalizedMap[normalized];
    }
    const diskCounts = readPreOverlay();
    if (diskCounts instanceof Map && diskCounts.size > 0 && typeof root === 'string' && root) {
      const candidates = [];
      try {
        const canonical = realpathSync(root);
        candidates.push(resolve(canonical, normalized));
      } catch { /* Fallback to unresolved root. */ }
      candidates.push(resolve(root, normalized));
      for (const candidate of candidates) {
        const value = diskCounts.get(candidate) ?? diskCounts.get(stripVerbatimPath(candidate));
        if (Number.isSafeInteger(value) && value >= 0) return value;
      }
    }
    return undefined;
  };
  return {
    authoredLineCount,
    authoredLineCounts: normalizedMap,
    resetForwardedCounts(next = null) {
      normalizedMap = normalizeAuthoredLineCounts(next);
    },
  };
}

export function installCompiledScenarioOverlay(compiledMap, { keepInstalled = false } = {}) {
  const stripVerbatim = path => path.startsWith('\\\\?\\UNC\\')
    ? '\\\\' + path.slice(8)
    : path.startsWith('\\\\?\\') ? path.slice(4) : path;
  const buildDocuments = map => {
    const next = new Map();
    if (!map || typeof map !== 'object' || Array.isArray(map)) return next;
    for (const [originalPath, content] of Object.entries(map)) {
      if (typeof content !== 'string') continue;
      const bytes = Buffer.from(content, 'utf8');
      for (const path of new Set([originalPath, stripVerbatim(originalPath)])) {
        next.set(path, bytes);
        next.set(resolve(path), bytes);
        try { next.set(realpathSync(path), bytes); } catch { /* Alias is unavailable. */ }
      }
    }
    return next;
  };
  let documents = buildDocuments(compiledMap);
  if (!keepInstalled && !documents.size) return () => {};
  const open = new Map();
  const names = ['lstatSync', 'statSync', 'fstatSync', 'openSync', 'closeSync', 'readSync', 'readFileSync'];
  const original = Object.fromEntries(names.map(name => [name, fs[name]]));
  const contentAt = path => {
    if (!documents.size || typeof path !== 'string') return undefined;
    const stripped = stripVerbatim(path);
    const content = documents.get(path) ?? documents.get(resolve(path))
      ?? documents.get(stripped) ?? documents.get(resolve(stripped));
    if (content) return content;
    try { return documents.get(realpathSync(path)); } catch { return undefined; }
  };
  const sized = (stat, content) => {
    if (stat?.isFile() && content) {
      stat.size = typeof stat.size === 'bigint' ? BigInt(content.length) : content.length;
    }
    return stat;
  };
  fs.lstatSync = (path, options) => sized(original.lstatSync(path, options), contentAt(path));
  fs.statSync = (path, options) => sized(original.statSync(path, options), contentAt(path));
  fs.fstatSync = (fd, options) => sized(original.fstatSync(fd, options), open.get(fd)?.content);
  fs.openSync = (path, flags, mode) => {
    const fd = original.openSync(path, flags, mode);
    const content = isReadOnlyOpenFlags(flags) && contentAt(path);
    if (content && original.fstatSync(fd).isFile()) open.set(fd, { content, offset: 0 });
    return fd;
  };
  fs.closeSync = fd => {
    open.delete(fd);
    return original.closeSync(fd);
  };
  fs.readSync = (fd, out, start, length, position) => {
    const entry = open.get(fd);
    if (!entry) return original.readSync(fd, out, start, length, position);
    if (typeof start === 'object' || start === undefined) {
      const options = start ?? {};
      start = options.offset ?? 0;
      length = options.length ?? out.byteLength - start;
      position = options.position ?? null;
    }
    const at = position == null ? entry.offset : Number(position);
    if (at >= entry.content.length) return 0;
    const count = entry.content.copy(out, start, at, at + length);
    if (position == null) entry.offset += count;
    return count;
  };
  fs.readFileSync = (path, options) => {
    const entry = open.get(path);
    const content = entry?.content ?? contentAt(path);
    if (!content) return original.readFileSync(path, options);
    if (!entry) {
      const flags = options?.flag ?? 'r';
      if (!isReadOnlyOpenFlags(flags)) return original.readFileSync(path, options);
      const fd = original.openSync(path, flags);
      try {
        if (!original.fstatSync(fd).isFile()) return original.readFileSync(fd, options);
      } finally {
        original.closeSync(fd);
      }
    }
    const bytes = entry ? content.subarray(entry.offset) : content;
    if (entry) entry.offset = content.length;
    const encoding = typeof options === 'string' ? options : options?.encoding;
    return encoding ? bytes.toString(encoding) : Buffer.from(bytes);
  };
  syncBuiltinESMExports();
  let restored = false;
  const cleanup = () => {
    if (restored) return;
    restored = true;
    process.removeListener('exit', cleanup);
    Object.assign(fs, original);
    syncBuiltinESMExports();
  };
  cleanup.replace = nextMap => {
    if (restored) return;
    documents = buildDocuments(nextMap);
  };
  process.once('exit', cleanup);
  return cleanup;
}

export function createMcpSnapshotReloader({
  runSnapshot,
  restoreOverlay,
  scopeOverlay = null,
  origReadFileSync = fs.readFileSync,
  authoredLinePort = null,
  ports = null,
  onPreOverlayCounts = null,
}) {
  return () => {
    // Parse/validate the new snapshot and refresh upload scope in place while active guards remain intact.
    // A failed parse or scope refresh must never tear down upload scoping or bindings guards.
    const snapshot = runSnapshot();
    if (!snapshot || snapshot.error || snapshot.status !== 0) {
      const detail = snapshot?.error?.message ?? `exit status ${String(snapshot?.status)}`;
      throw new Error(`MCP snapshot reload failed: ${detail}`);
    }
    const parsed = JSON.parse(snapshot.stdout);
    if (!parsed || typeof parsed !== 'object' || Array.isArray(parsed)) {
      throw new Error('Invalid MCP snapshot payload: expected JSON object.');
    }
    const documents = parsed;
    const nextPreOverlayAuthoredCounts = measurePreOverlayAuthoredLineCounts(documents, origReadFileSync);
    if (typeof scopeOverlay?.refresh === 'function') {
      scopeOverlay.refresh();
    }
    if (typeof restoreOverlay?.replace === 'function') {
      restoreOverlay.replace(documents);
    }
    if (typeof onPreOverlayCounts === 'function') {
      onPreOverlayCounts(nextPreOverlayAuthoredCounts);
    }
    authoredLinePort?.resetForwardedCounts?.(null);
    if (ports) delete ports.authoredLineCounts;
    return documents;
  };
}

// ---------------------------------------------------------------------------
// Visual-card (.prompt.svg / .arch.svg) upload exclusion (keep *.ui.svg)
// ---------------------------------------------------------------------------

export function isExcludedPromptSvgPath(rawPath) {
  if (typeof rawPath !== 'string' || !rawPath.trim()) return false;
  const pathPart = rawPath.trim().split(/[?#]/, 1)[0];
  let decoded = pathPart;
  try { decoded = decodeURIComponent(pathPart); } catch {
    try { decoded = decodeURI(pathPart); } catch { /* keep raw */ }
  }
  const base = decoded.replaceAll('\\', '/').split('/').at(-1)?.toLowerCase() ?? '';
  return base.endsWith('.prompt.svg') || base.endsWith('.arch.svg');
}

function isSafeRepoRelPath(rel) {
  if (typeof rel !== 'string' || !rel || rel === '.' || rel.includes('\\') || /[\0-\x1f]/.test(rel)) return false;
  if (rel.startsWith('/') || /^[A-Za-z]:/.test(rel)) return false;
  const parts = rel.split('/');
  return !parts.includes('..') && parts[0] !== '.git';
}

function stripMarkdownFences(text) {
  const out = [];
  let fenceChar = null;
  let fenceLen = 0;
  for (const line of String(text).split(/\r?\n/)) {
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
    out.push(line);
  }
  return out.join('\n');
}

function decodeExcludedSvgTarget(raw) {
  if (typeof raw !== 'string') return null;
  const trimmed = raw.trim();
  if (!trimmed || trimmed.startsWith('#') || /^(?:[a-z][a-z0-9+.-]*:|\/\/)/i.test(trimmed)) return null;
  const pathPart = trimmed.split(/[?#]/, 1)[0];
  if (!pathPart || pathPart.startsWith('/') || pathPart.includes('\\')) return null;
  let decoded;
  try { decoded = decodeURIComponent(pathPart); } catch {
    try { decoded = decodeURI(pathPart); } catch { return null; }
  }
  if (!decoded || decoded.startsWith('/') || decoded.includes('\\') || !isExcludedPromptSvgPath(decoded)) return null;
  return decoded;
}

function extractRawExcludedSvgRefs(text, isJson) {
  if (typeof text !== 'string' || !/\.(?:prompt|arch)\.svg/i.test(text)) return [];
  const rawTargets = [];
  if (isJson) {
    for (const m of text.matchAll(/"([^"\\\r\n]+\.(?:prompt|arch)\.svg(?:[?#][^"\\\r\n]*)?)"/gi)) {
      rawTargets.push(m[1]);
    }
  } else {
    const prose = stripMarkdownFences(text);
    for (const m of prose.matchAll(/!?\[[^\]\r\n]*\]\(\s*(?:<([^<>\r\n]+)>|([^\s()<>]+(?:\([^\s()<>]*\)[^\s()<>]*)*))/g)) {
      rawTargets.push(m[1] ?? m[2]);
    }
    for (const m of prose.matchAll(/^ {0,3}\[[^\]\r\n]+\]:[ \t]*(?:<([^>\r\n]+)>|(\S+))/gm)) {
      rawTargets.push(m[1] ?? m[2]);
    }
    for (const m of prose.matchAll(/`([^`\r\n]+)`/g)) {
      rawTargets.push(m[1]);
    }
    for (const m of prose.matchAll(/\b(?:src|href)\s*=\s*(?:"([^"]+)"|'([^']+)'|([^\s"'=<>`]+))/gi)) {
      rawTargets.push(m[1] ?? m[2] ?? m[3]);
    }
  }
  const decoded = [];
  for (const raw of rawTargets) {
    const target = decodeExcludedSvgTarget(raw);
    if (target) decoded.push(target);
  }
  return decoded;
}

function collectVirtualExcludedSvgPaths(rootAbs, origSpawnSync, origLstatSync, origReadFileSync, scope = null) {
  const extraGitPaths = new Set();
  const virtualDirs = new Set();
  const listed = origSpawnSync('git', ['ls-files', '-z', '-co', '--exclude-standard'], {
    cwd: rootAbs,
    maxBuffer: 512 * 1024 * 1024,
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  if (listed.status !== 0 || !listed.stdout) return { extraGitPaths, virtualDirs };
  const gitVisible = new Set(listed.stdout.toString('utf8').split('\0').filter(Boolean));
  const existsOnDisk = rel => {
    try { origLstatSync(join(rootAbs, rel)); return true; } catch { return false; }
  };
  for (const file of gitVisible) {
    if (scope?.configured && !allowsUploadPath(scope.policy, file, scope.workspaceAllowedPaths).allowed) {
      continue;
    }
    const isMd = file.endsWith('.md');
    const isJson = file === 'pdd-source.json' || (file.endsWith('.json') && /(?:^|\/)tests?\//i.test(file));
    if (!isMd && !isJson) continue;
    let text;
    try {
      const fullPath = join(rootAbs, file);
      const st = origLstatSync(fullPath);
      if (!st.isFile() || st.size > 10 * 1024 * 1024) continue;
      if (scope?.configured) {
        checkRegularNoSymlink(rootAbs, file, scope.origIo);
      }
      text = origReadFileSync(fullPath, 'utf8');
    } catch {
      continue;
    }
    for (const decoded of extractRawExcludedSvgRefs(text, isJson)) {
      const relative = posix.normalize(posix.join(posix.dirname(file), decoded));
      const fromRoot = posix.normalize(decoded.replace(/^\.\//, ''));
      const relOk = isSafeRepoRelPath(relative) && isExcludedPromptSvgPath(relative);
      const rootOk = isSafeRepoRelPath(fromRoot) && isExcludedPromptSvgPath(fromRoot);
      if ((relOk && gitVisible.has(relative)) || (rootOk && gitVisible.has(fromRoot))) continue;
      if (relOk && existsOnDisk(relative)) extraGitPaths.add(relative);
      else if (rootOk && fromRoot !== relative && existsOnDisk(fromRoot)) extraGitPaths.add(fromRoot);
      else if (relOk) extraGitPaths.add(relative);
      else if (rootOk) extraGitPaths.add(fromRoot);
    }
  }
  for (const rel of extraGitPaths) {
    const parts = rel.split('/');
    for (let i = 1; i < parts.length; i += 1) {
      const dir = parts.slice(0, i).join('/');
      if (!existsOnDisk(dir)) virtualDirs.add(dir);
    }
  }
  return { extraGitPaths, virtualDirs };
}

/**
 * Scoped read-only pre-capture overlay so @promptdriven/runtime-client treats any
 * excluded *.prompt.svg / *.arch.svg reference as a 0-byte virtual file during
 * discovery and capture:
 * - Undrawn or .gitignore'd *.prompt.svg / *.arch.svg links never fail closed (exit 4).
 * - Oversized *.prompt.svg / *.arch.svg files (>10 MB) never trip LIMITS.bytes.
 * - *.ui.svg and all other files pass through untouched; zero repo files are mutated.
 */
export function withExcludedPromptSvgOverlay(root, fn, scope = null) {
  if (typeof root !== 'string' || !root || !existsSync(root)) return fn();
  const rootAbs = resolve(root);
  let rootReal = rootAbs;
  try { rootReal = realpathSync(rootAbs); } catch { /* keep rootAbs */ }
  const roots = rootReal === rootAbs ? [rootAbs] : [rootAbs, rootReal];
  const rootPrefixes = roots.map(r => (r.endsWith(sep) ? r : r + sep));
  const rootSet = new Set(roots);

  const origLstat = fs.lstatSync;
  const origStat = fs.statSync;
  const origOpen = fs.openSync;
  const origReadFile = fs.readFileSync;
  const origSpawnSync = childProcess.spawnSync;

  const { extraGitPaths, virtualDirs } = collectVirtualExcludedSvgPaths(
    rootAbs,
    origSpawnSync,
    origLstat,
    origReadFile,
    scope,
  );
  const tmpRoot = mkdtempSync(join(tmpdir(), 'pdd-svg-excl-'));
  const emptyFile = join(tmpRoot, 'empty.svg');
  const emptyDir = join(tmpRoot, 'dir');
  writeFileSync(emptyFile, Buffer.alloc(0));
  mkdirSync(emptyDir);

  const relativeUnderRoot = p => {
    if (typeof p !== 'string') return null;
    const abs = resolve(p);
    for (const prefix of rootPrefixes) {
      if (abs.startsWith(prefix)) {
        return abs.slice(prefix.length).replaceAll('\\', '/');
      }
    }
    return null;
  };
  const mapStatPath = p => {
    const rel = relativeUnderRoot(p);
    if (!rel) return p;
    if (isExcludedPromptSvgPath(rel)) return emptyFile;
    if (virtualDirs.has(rel)) return emptyDir;
    return p;
  };
  const mapReadPath = p => {
    const rel = relativeUnderRoot(p);
    if (rel && isExcludedPromptSvgPath(rel)) return emptyFile;
    return p;
  };

  fs.lstatSync = function (p, opts) {
    const mapped = mapStatPath(p);
    return arguments.length > 1 ? origLstat.call(this, mapped, opts) : origLstat.call(this, mapped);
  };
  fs.statSync = function (p, opts) {
    const mapped = mapStatPath(p);
    return arguments.length > 1 ? origStat.call(this, mapped, opts) : origStat.call(this, mapped);
  };
  fs.openSync = function (p, flags, mode) {
    const mapped = isReadOnlyOpenFlags(flags) ? mapReadPath(p) : p;
    if (arguments.length === 1) return origOpen.call(this, mapped);
    if (arguments.length === 2) return origOpen.call(this, mapped, flags);
    return origOpen.call(this, mapped, flags, mode);
  };
  fs.readFileSync = function (p, opts) {
    const mapped = mapReadPath(p);
    return arguments.length > 1 ? origReadFile.call(this, mapped, opts) : origReadFile.call(this, mapped);
  };
  if (extraGitPaths.size > 0) {
    const sortedExtra = [...extraGitPaths].sort();
    childProcess.spawnSync = function (cmd, args, opts) {
      const res = origSpawnSync.apply(this, arguments);
      if (
        cmd === 'git'
        && Array.isArray(args)
        && args[0] === 'ls-files'
        && args.includes('-z')
        && res?.status === 0
        && res.stdout != null
      ) {
        const cwdAbs = resolve(opts?.cwd ?? process.cwd());
        let cwdReal = cwdAbs;
        try { cwdReal = realpathSync(cwdAbs); } catch { /* keep */ }
        if (rootSet.has(cwdAbs) || rootSet.has(cwdReal)) {
          const rawText = Buffer.isBuffer(res.stdout) ? res.stdout.toString('utf8') : String(res.stdout);
          const existing = new Set(rawText.split('\0').filter(Boolean));
          const toAdd = sortedExtra.filter(rel => !existing.has(rel));
          if (toAdd.length > 0) {
            const suffix = (rawText.length > 0 && !rawText.endsWith('\0') ? '\0' : '') + toAdd.join('\0') + '\0';
            res.stdout = Buffer.isBuffer(res.stdout)
              ? Buffer.concat([res.stdout, Buffer.from(suffix, 'utf8')])
              : rawText + suffix;
          }
        }
      }
      return res;
    };
  }
  syncBuiltinESMExports();
  try {
    return fn();
  } finally {
    fs.lstatSync = origLstat;
    fs.statSync = origStat;
    fs.openSync = origOpen;
    fs.readFileSync = origReadFile;
    childProcess.spawnSync = origSpawnSync;
    syncBuiltinESMExports();
    try { rmSync(tmpRoot, { recursive: true, force: true }); } catch { /* ignore */ }
  }
}

function tarOctal(header, offset, length, value) {
  header.write(`${value.toString(8).padStart(length - 1, '0')}\0`, offset, length, 'latin1');
}

function tarHeader(name, size, type) {
  const header = Buffer.alloc(512);
  header.write(name, 0, 100, 'utf8');
  tarOctal(header, 100, 8, 0o600);
  tarOctal(header, 108, 8, 0);
  tarOctal(header, 116, 8, 0);
  tarOctal(header, 124, 12, size);
  tarOctal(header, 136, 12, 0);
  header.fill(0x20, 148, 156);
  header.write(type, 156, 1, 'latin1');
  header.write('ustar\0', 257, 6, 'latin1');
  header.write('00', 263, 2, 'latin1');
  tarOctal(header, 329, 8, 0);
  tarOctal(header, 337, 8, 0);
  let sum = 0;
  for (const byte of header) sum += byte;
  header.write(`${sum.toString(8).padStart(6, '0')}\0 `, 148, 8, 'latin1');
  return header;
}

function tarPad(size) {
  return Buffer.alloc((512 - (size % 512)) % 512);
}

function tarPaxRecord(key, value) {
  const body = ` ${key}=${value}\n`;
  let length = Buffer.byteLength(body) + 1;
  while (Buffer.byteLength(`${length}${body}`) !== length) length += 1;
  return Buffer.from(`${length}${body}`, 'utf8');
}

// Deterministic POSIX ustar archive matching @promptdriven/runtime-client tarFiles().
export function buildTarArchive(entries) {
  const parts = [];
  for (const entry of entries) {
    const path = entry.path;
    const bytes = Buffer.isBuffer(entry.bytes) ? entry.bytes : Buffer.from(entry.bytes ?? '');
    let name = path;
    if (Buffer.byteLength(path) > 100 || /[^\x20-\x7e]/.test(path)) {
      const record = tarPaxRecord('path', path);
      parts.push(tarHeader('PaxHeader', record.length, 'x'), record, tarPad(record.length));
      name = path.replace(/[^\x20-\x7e]/g, '_').slice(-100);
    }
    parts.push(tarHeader(name, bytes.length, '0'), bytes, tarPad(bytes.length));
  }
  parts.push(Buffer.alloc(1024));
  return Buffer.concat(parts);
}

function entryPathOf(entry) {
  return typeof entry === 'string' ? entry : entry?.path ?? '';
}

function isExcludedArchGraphPath(rawPath) {
  if (typeof rawPath !== 'string' || !rawPath) return false;
  return rawPath.trim().replaceAll('\\', '/').replace(/^\.\//, '') === ARCH_GRAPH_REL_PATH;
}

function isExcludedCapturePath(rawPath) {
  return isExcludedPromptSvgPath(rawPath) || isExcludedArchGraphPath(rawPath);
}

function isExcludedRef(ref) {
  if (typeof ref === 'string') return isExcludedCapturePath(ref);
  if (!ref || typeof ref !== 'object') return false;
  return isExcludedCapturePath(ref.target ?? ref.path ?? ref.to ?? ref.file ?? '');
}

export function stripExcludedPromptSvgsFromCapture(capture) {
  if (!capture || typeof capture !== 'object') return capture;
  const hasExcluded =
    (Array.isArray(capture.files) && capture.files.some(entry => isExcludedCapturePath(entryPathOf(entry))))
    || (Array.isArray(capture.sources) && capture.sources.some(entry => isExcludedCapturePath(entryPathOf(entry))))
    || (Array.isArray(capture.clauses) && capture.clauses.some(item => isExcludedCapturePath(item?.path)))
    || (Array.isArray(capture.dirty_files) && capture.dirty_files.some(path => isExcludedCapturePath(path)))
    || (Array.isArray(capture.reads) && capture.reads.some(item => isExcludedCapturePath(entryPathOf(item))))
    || (Array.isArray(capture.references) && capture.references.some(isExcludedRef))
    || (Array.isArray(capture.prunedSiblingPaths) && capture.prunedSiblingPaths.some(path => isExcludedCapturePath(path)))
    || (capture.raw_file_hashes && typeof capture.raw_file_hashes === 'object'
      && Object.keys(capture.raw_file_hashes).some(path => isExcludedCapturePath(path)))
    || (Array.isArray(capture.stories) && capture.stories.some(story =>
      (Array.isArray(story?.files) && story.files.some(entry => isExcludedCapturePath(entryPathOf(entry))))
      || (Array.isArray(story?.references) && story.references.some(isExcludedRef))));
  if (!hasExcluded) return capture;

  const next = { ...capture };
  if (Array.isArray(capture.files)) {
    next.files = capture.files.filter(entry => !isExcludedCapturePath(entryPathOf(entry)));
  }
  if (Array.isArray(capture.sources)) {
    next.sources = capture.sources.filter(entry => !isExcludedCapturePath(entryPathOf(entry)));
  }
  if (Array.isArray(capture.clauses)) {
    next.clauses = capture.clauses.filter(item => !isExcludedCapturePath(item?.path));
  }
  if (Array.isArray(capture.dirty_files)) {
    next.dirty_files = capture.dirty_files.filter(path => !isExcludedCapturePath(path));
    if (capture.source_dirty !== null && capture.source_dirty !== undefined) {
      next.source_dirty = next.dirty_files.length > 0;
    }
  }
  if (Array.isArray(capture.reads)) {
    next.reads = capture.reads.filter(item => !isExcludedCapturePath(entryPathOf(item)));
  }
  if (Array.isArray(capture.references)) {
    next.references = capture.references.filter(ref => !isExcludedRef(ref));
  }
  if (Array.isArray(capture.prunedSiblingPaths)) {
    next.prunedSiblingPaths = capture.prunedSiblingPaths.filter(path => !isExcludedCapturePath(path));
  }
  if (capture.raw_file_hashes && typeof capture.raw_file_hashes === 'object') {
    next.raw_file_hashes = Object.fromEntries(
      Object.entries(capture.raw_file_hashes).filter(([path]) => !isExcludedCapturePath(path)),
    );
  }
  if (Array.isArray(capture.stories)) {
    next.stories = capture.stories.map(story => {
      if (!story || typeof story !== 'object') return story;
      const updated = { ...story };
      if (Array.isArray(story.files)) {
        updated.files = story.files.filter(entry => !isExcludedCapturePath(entryPathOf(entry)));
      }
      if (Array.isArray(story.references)) {
        updated.references = story.references.filter(ref => !isExcludedRef(ref));
      }
      return updated;
    });
  }
  if (typeof capture.bytes === 'number') {
    if (Array.isArray(next.files) && next.files.every(file => typeof file?.size === 'number')) {
      next.bytes = next.files.reduce((sum, file) => sum + file.size, 0);
    } else if (Array.isArray(next.sources)) {
      next.bytes = next.sources.reduce((sum, file) => sum + Buffer.byteLength(file.bytes ?? ''), 0);
    }
  }
  if (Array.isArray(next.sources) && (capture.tar !== undefined || typeof capture.sha256 === 'string')) {
    const tar = buildTarArchive(next.sources);
    if (capture.tar !== undefined) next.tar = tar;
    if (typeof capture.sha256 === 'string') {
      next.sha256 = createHash('sha256').update(tar).digest('hex');
    }
  }
  return next;
}

export function buildHostPorts({
  env = process.env,
  activeVersion = null,
  clientVersion = null,
  liveLocal = false,
  terminalOutput,
  runtimeMod = null,
  payloadOptions = null,
  payloadCwd = null,
  payloadTargetLabel = '',
  runtimeScope = null,
  repoMetadata = null,
  authoredLineCount = null,
  authoredLineCounts = null,
} = {}) {
  const byText = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
  const folders = value => value.split('/').slice(0, -1);
  const storyName = value => basename(value).replace(/\.md$/, '');
  const listed = items => (items.length < 3 ? items.join(' and ') : `${items.slice(0, -1).join(', ')} and ${items.at(-1)}`);
  const isStoryPath = path =>
    path.endsWith('.md') && folders(path).includes('user_stories') && !/^(?:plan|readme)\.md$/i.test(basename(path));
  const hasAcceptance = text =>
    typeof text === 'string' && AC_HEADING.test(text.replace(/^\uFEFF/, '').replace(/\r\n?/g, '\n'));
  const expectedTestPath = storyPath => {
    const parts = folders(storyPath);
    return [...parts.slice(0, parts.lastIndexOf('user_stories')), 'tests', `${storyName(storyPath)}.json`].join('/');
  };
  const isCandidateScenarioJson = path => {
    if (typeof path !== 'string' || !path.toLowerCase().endsWith('.json')) return false;
    const normalized = path.replaceAll('\\', '/');
    if (normalized.startsWith('.pdd/records/')) return false;
    const parts = normalized.split('/');
    const base = parts.at(-1) ?? '';
    const dirs = parts.slice(0, -1);
    let lastTestDir = -1;
    for (let i = dirs.length - 1; i >= 0; i -= 1) {
      const seg = dirs[i].toLowerCase();
      if (seg === 'test' || seg === 'tests') { lastTestDir = i; break; }
    }
    if (lastTestDir < 0) return false;
    if (dirs.slice(lastTestDir + 1).some(part => NON_SCENARIO_DIRS.has(part.toLowerCase()))) return false;
    return !NON_SCENARIO_NAME_RE.test(base);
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
        tests.push({
          path, files: [path], story: base, storyPath: null, storyPaths: stories,
          problem: `${path} matches ${stories.length} Stories: ${listed(stories)}. Rename one.`,
        });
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
    return typeof state === 'string' && Object.hasOwn(EXIT_CODES, state) ? EXIT_CODES[state] : 3;
  };
  const exitCodeFor = (outcomes, options, ports = {}) => exitFor(ports.outcomeOverall(outcomes, options));
  const pkgVersion = clientVersion || (() => {
    try { return JSON.parse(readFileSync(join(HERE, '..', 'package.json'), 'utf8')).version ?? null; } catch { return null; }
  })();
  const outputPort = stream => typeof terminalOutput === 'boolean'
    ? { isTTY: terminalOutput, write: stream.write.bind(stream) }
    : stream;
  const scopeRoot = runtimeScope?.root
    ?? (payloadCwd ? (findGitRoot(payloadCwd) ?? payloadCwd) : null);
  let fetchGuardConfig = null;
  if (runtimeScope?.configured && scopeRoot) {
    fetchGuardConfig = {
      root: scopeRoot,
      policy: runtimeScope.policy,
      workspaceAllowedPaths: runtimeScope.workspaceAllowedPaths,
      ioOverrides: runtimeScope.origIo,
    };
  } else if (scopeRoot && existsSync(scopeRoot)) {
    const loadedPolicy = loadRuntimeUploadPolicy(scopeRoot);
    if (loadedPolicy.configured) {
      fetchGuardConfig = {
        root: scopeRoot,
        policy: loadedPolicy,
        workspaceAllowedPaths: loadPhysicalWorkspaceAllowedPaths(scopeRoot),
      };
    }
  }
  const baseFetch = withJobContextHeaders(
    createHintAwareFetch({ activeVersion, env }),
    { cwd: payloadCwd || process.cwd(), env, repoMetadata },
  );
  const guardedFetch = fetchGuardConfig
    ? withRuntimeScopeFetchGuard(baseFetch, fetchGuardConfig)
    : baseFetch;
  const nonInteractiveHost = hasNonInteractiveEnv(env) && !hasExplicitInteractiveOption(payloadOptions);
  const basePorts = {
    env,
    stdout: outputPort(process.stdout),
    stderr: outputPort(process.stderr),
    ...(nonInteractiveHost ? {
      interactive: false,
      ...(payloadOptions?.['--agent'] === undefined ? { agentBridge: false } : {}),
    } : {}),
    gh: createGhPort(env),
    clientVersion: pkgVersion,
    fetch: guardedFetch,
    isStoryPath,
    hasAcceptance,
    expectedTestPath,
    matchTests,
    orphanSummary,
    selectTests,
    whyNoTests,
    NO_TESTS,
    noTestsMessage: NO_TESTS,
    exitFor,
    exitCodeFor,
    promptTestsLabel: 'Prompt tests',
    tryLauncherUrl: TRY_DOORS_URL,
    openUrl: (rawUrl, { direct = false } = {}) => new Promise((done) => {
      try {
        // The Rust bridge captures the runner's streams and reports both parent TTYs.
        const url = direct === true ? billingOpenUrl(rawUrl, {
          stdoutIsTTY: terminalOutput ?? process.stdout.isTTY,
          stderrIsTTY: terminalOutput ?? process.stderr.isTTY,
          options: payloadOptions,
          env,
        }) : buildHostedEmbedOpenUrl(rawUrl, {
          direct: Boolean(payloadOptions?.['--direct']),
          env,
          repoSlug: isRepoMetadataOptedOut(env, repoMetadata)
            ? ''
            : (repoMetadata && typeof repoMetadata === 'object'
              ? String(repoMetadata.repo_slug || '')
              : detectRepoSlug(payloadCwd || process.cwd())),
          label: String(payloadTargetLabel || ''),
        });
        if (url === null) { done(false); return; }
        const { cmd, args } = openerCommand(url);
        const child = spawn(cmd, args, { stdio: 'ignore', env, windowsVerbatimArguments: process.platform === 'win32' });
        let settled = false;
        const finish = (ok) => { if (!settled) { settled = true; done(ok); } };
        const timer = setTimeout(() => finish(true), 10000);
        child.once('error', () => { clearTimeout(timer); finish(false); });
        child.once('exit', (code) => { clearTimeout(timer); finish(code === 0); });
      } catch {
        done(false);
      }
    }),
    lintSvgLayouts: () => [],
    promptPath: () => null,
    askApproval: async () => false,
    loadAgentDefinitions: () => [],
    discoverAgents: () => [],
    askAgent: async () => { throw new Error('Agent chat requires an agent adapter.'); },
    parseProductDocuments: parseProductDocsSimple,
    parseProductWorldWriters,
    evidenceEligibility: () => ({ state: 'eligible' }),
    ...(typeof runtimeMod?.sourceFilePort === 'function' ? { localLintSourcePort: runtimeMod.sourceFilePort } : {}),
    ...(typeof authoredLineCount === 'function' ? { authoredLineCount } : {}),
    ...(authoredLineCounts ? { authoredLineCounts } : {}),
    ...(liveLocal ? { liveLocal: createLiveLocalHost(env, terminalOutput) } : {}),
  };
  if (typeof runtimeMod?.captureSource === 'function') {
    // Wrap captureSource (without isDefaultCapture, because runtime-door.mjs directCapture
    // and runtime-check-plan.mjs bypass ports.captureSource when isDefaultCapture === true)
    // so every runtime-client path (check, --files, --affected, try, try-doors, mcp,
    // saved-evidence) pre-excludes and post-strips *.prompt.svg and *.arch.svg visual cards.
    const captureSource = (root, options = {}, callPorts) => {
      const effectivePorts = callPorts && typeof callPorts === 'object'
        ? { ...basePorts, ...callPorts, captureSource: undefined, capture: undefined }
        : basePorts;
      const scope = installRuntimeScopeOverlay(root);
      try {
        if (scope.configured && Array.isArray(options?.tests)) {
          for (const rawTest of options.tests) {
            if (typeof rawTest !== 'string' || !rawTest) continue;
            const rel = rawTest.replace(/^\.\//, '');
            const decision = allowsUploadPath(scope.policy, rel, scope.workspaceAllowedPaths);
            if (!decision.allowed) {
              throw new RuntimeScopeError(
                'runtime-upload-outside-allowlist',
                `${rel}: blocked by pdd.json runtime upload policy (${decision.reason}).`,
              );
            }
            checkRegularNoSymlink(root, rel, scope.origIo);
          }
        }
        const captured = stripExcludedPromptSvgsFromCapture(
          withExcludedPromptSvgOverlay(
            root,
            () => runtimeMod.captureSource(root, options, effectivePorts),
            scope,
          ),
        );
        return scope.configured
          ? assertCaptureAllowed(root, scope.policy, scope.workspaceAllowedPaths, captured, scope.origIo)
          : captured;
      } finally {
        scope.cleanup();
      }
    };
    return { ...basePorts, captureSource, capture: captureSource };
  }
  return basePorts;
}

// ---------------------------------------------------------------------------
// Command execution
// ---------------------------------------------------------------------------

export function runtimeSupportsSingleRequest(mod) {
  return typeof mod?.runCheck === 'function' && mod.runCheck.supportsSingleRequest === true;
}

export function singleRequestUnsupportedMessage(version) {
  const ver = typeof version === 'string' && version.trim() ? ` (${version.trim()})` : '';
  return `The loaded ${RUNTIME_CLIENT_PACKAGE_NAME}${ver} does not support --single-request (missing runCheck.supportsSingleRequest === true). Run \`pdd update\` or update ${RUNTIME_CLIENT_PACKAGE_NAME}.`;
}

async function loadRuntimeEntry(env = process.env) {
  const located = resolveRuntimeClientLocation(env);
  if (!located) {
    throw Object.assign(
      new Error('The @promptdriven/runtime-client package is not installed. Run `pdd update` or `npm install -g @promptdriven/pdd`.'),
      { exitCode: 5 },
    );
  }
  const mod = await import(pathToFileURL(join(located.dir, 'src', 'runtime', 'index.mjs')).href);
  return { mod, located };
}

function findGitRoot(cwd) {
  if (!cwd) return null;
  const res = spawnSync('git', ['rev-parse', '--show-toplevel'], { cwd, encoding: 'utf8', timeout: 5000 });
  if (res.status === 0 && res.stdout.trim()) return res.stdout.trim();
  return null;
}

function isSafeSameOriginReportUrl(rawUrl, origin) {
  if (typeof rawUrl !== 'string' || !rawUrl.trim()) return false;
  try {
    const parsed = new URL(rawUrl);
    const base = new URL(origin);
    if (parsed.protocol !== 'http:' && parsed.protocol !== 'https:') return false;
    if (parsed.username || parsed.password) return false;
    if (parsed.origin !== base.origin) return false;
    return parsed.pathname.startsWith('/r/');
  } catch {
    return false;
  }
}

async function runRequestLookup({ mod, located, payload, env }) {
  const reqId = payload.request_id;
  const asJson = Boolean(payload.json);
  const origin = mod.runtimeOrigin(env);
  const fetchFn = createHintAwareFetch({ activeVersion: located.version, env });
  const token = env.PDD_RUNTIME_TOKEN?.trim()
    || env.GH_TOKEN?.trim()
    || env.GITHUB_TOKEN?.trim()
    || (() => {
      const gh = spawnSync('gh', ['auth', 'token'], { encoding: 'utf8', env, timeout: 5000 });
      return gh.status === 0 ? gh.stdout.trim() : '';
    })();
  if (!token) {
    process.stderr.write('Run gh auth login to use the Prompt Interpreter.\n');
    return 5;
  }
  const row = {
    test: '-', story: '-', title: '-', state: 'unknown', reason_code: null, reason: null,
    request_ids: [reqId], calls: 0, accounting_complete: false, seconds: null, report_url: null,
  };
  try {
    const res = await fetchFn(`${origin.replace(/\/$/, '')}/v1/runs/${encodeURIComponent(reqId)}`, {
      headers: { Authorization: `Bearer ${token}`, Accept: 'application/json' },
    });
    if (res.status === 200) {
      const doc = await res.json();
      if ((doc.requestId && doc.requestId !== reqId) || (doc.id && doc.id !== reqId) || (doc.command && doc.command !== 'check')) {
        row.reason_code = 'job-identity-mismatch';
        row.reason = 'The interpreter answered with another request ID or command.';
      } else {
        row.state = doc.state || 'unknown';
        row.test = doc.scenario || doc.test || '-';
        row.story = doc.story || '-';
        row.calls = doc.usage?.calls ?? doc.usage?.ai_calls ?? doc.result?.calls ?? 0;
        row.accounting_complete = doc.usage?.accounting_complete ?? ['passed', 'failed', 'refused', 'not_run', 'not run'].includes(row.state);
        const rawReportUrl = doc.report_url ?? doc.result?.report_url ?? null;
        row.report_url = isSafeSameOriginReportUrl(rawReportUrl, origin) ? rawReportUrl : null;
        row.engine_sha = doc.engine_sha ?? null;
        if (env.PDD_INTERNAL_TELEMETRY === '1') {
          row.requested_model = doc.usage?.model ?? doc.usage?.requested_model ?? null;
        }
        row.reason_code = doc.reason_code ?? doc.result?.reason_code ?? doc.error?.code ?? null;
        row.reason = doc.reason ?? doc.result?.reason ?? doc.error?.message ?? null;
        row.checks = doc.result?.checks ?? null;
        row.failed_checks = doc.result?.failed_checks ?? null;
        row.refusals = doc.result?.refusals ?? doc.result?.problems ?? null;
      }
    } else if (res.status === 404) {
      row.reason_code = 'run-not-found';
      row.reason = 'pdd could not read this run.';
    } else if (res.status === 410) {
      row.reason_code = 'result-expired';
      row.reason = 'The result expired.';
    } else {
      row.reason_code = `http-${res.status}`;
      row.reason = `pdd could not read this run (HTTP ${res.status}).`;
    }
  } catch (err) {
    row.reason_code = 'network-error';
    row.reason = String(err?.message || err);
    process.stderr.write(`${row.reason}\n`);
  }
  const ports = buildHostPorts({ env, activeVersion: located.version });
  const exitCode = ports.exitFor(row.state);
  if (asJson) {
    const callsLabel = row.calls === 1 ? '1 AI call' : `${row.calls} AI calls`;
    const summary = `${mod.summaryLine([row], null, ports)} (${callsLabel})`;
    const out = {
      schema_version: 'pdd-runtime.check-result.v1',
      ok: exitCode === 0,
      batch: null,
      repo: findGitRoot(payload.cwd),
      exit_code: exitCode,
      summary_line: summary,
      ...(row.report_url ? { report_url: row.report_url } : {}),
      rows: [{ ...row, request_id: reqId }],
      warnings: [],
    };
    process.stdout.write(JSON.stringify(out) + '\n');
  } else {
    process.stdout.write(mod.renderText({
      rows: [row], exitCode, recovery: `pdd test --request ${reqId}`,
    }, ports));
  }
  return exitCode;
}

const BINDING_HEADER_RE = /^Bindings: .+; boundary: /;
const BINDING_ENTRY_RE = /^[^:\n]+: [^:\n]+: [^:\n]+: (?:bound|missing|ambiguous|unresolved|skipped|unmatched)(?:;|$)/;
const FILES_NOISE_RE = /^(?:Local read \([^)\n]+\): |(?:Runtime|Interpreter) coverage: |Module binding coverage unavailable: )/;

export function isBindingTraceLine(line) {
  return BINDING_HEADER_RE.test(line)
    || (BINDING_ENTRY_RE.test(line) && line.includes('; considered: '));
}

export function isFilesStderrNoiseLine(line) {
  return isBindingTraceLine(line) || FILES_NOISE_RE.test(line);
}

export function formatExplainBindingLine(line, { verbose = false } = {}) {
  if (verbose || !BINDING_ENTRY_RE.test(line)) return line;
  const marker = '; considered: ';
  const idx = line.indexOf(marker);
  if (idx < 0) return line;
  const prefix = line.slice(0, idx + marker.length);
  const rest = line.slice(idx + marker.length);
  const repairIdx = rest.indexOf('; repair: ');
  const consideredPart = repairIdx >= 0 ? rest.slice(0, repairIdx) : rest;
  const suffix = repairIdx >= 0 ? rest.slice(repairIdx) : '';
  const items = consideredPart.split(', ').filter(Boolean);
  const kept = [];
  let omitted = 0;
  for (const item of items) {
    if (item.endsWith(' (wrong-name)')) omitted += 1;
    else kept.push(item);
  }
  if (omitted === 0) return line;
  const noun = omitted === 1 ? 'candidate' : 'candidates';
  const summary = kept.length > 0
    ? `${kept.join(', ')} (+${omitted} wrong-name ${noun} omitted; pass --verbose for all)`
    : `${omitted} wrong-name ${noun} omitted; pass --verbose for all`;
  return `${prefix}${summary}${suffix}`;
}

export function wrapLineFilteredStream(stream, transformLine) {
  const decoder = new StringDecoder('utf8');
  let pending = '';
  const emit = text => {
    if (text) stream.write(text);
  };
  return {
    isTTY: Boolean(stream?.isTTY),
    write(chunk, encoding, cb) {
      const done = typeof encoding === 'function' ? encoding : cb;
      pending += typeof chunk === 'string'
        ? chunk
        : decoder.write(Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk));
      let nl = pending.indexOf('\n');
      while (nl >= 0) {
        const line = pending.slice(0, nl);
        pending = pending.slice(nl + 1);
        const mapped = transformLine(line);
        if (mapped !== null && mapped !== undefined) emit(`${mapped}\n`);
        nl = pending.indexOf('\n');
      }
      if (typeof done === 'function') done();
      return true;
    },
    flush() {
      pending += decoder.end();
      if (!pending) return;
      const line = pending;
      pending = '';
      const mapped = transformLine(line);
      if (mapped !== null && mapped !== undefined) emit(mapped);
    },
  };
}

export function flushStream(stream) {
  return new Promise(resolveFlush => {
    if (
      !stream
      || typeof stream.write !== 'function'
      || stream.destroyed
      || stream.errored
      || stream.writableEnded
      || stream.writableFinished
      || !stream.writable
    ) {
      resolveFlush();
      return;
    }
    let settled = false;
    const done = () => {
      if (settled) return;
      settled = true;
      stream.removeListener('close', onEnd);
      stream.removeListener('finish', onEnd);
      stream.removeListener('error', onError);
      resolveFlush();
    };
    const onEnd = () => done();
    const onError = () => done();
    stream.once('close', onEnd);
    stream.once('finish', onEnd);
    stream.once('error', onError);
    try {
      if (typeof stream.uncork === 'function') {
        while (stream.writableCorked > 0) stream.uncork();
      }
      stream.write('', err => {
        if (err) {
          // Keep the error listener attached through the next tick so Node's
          // deferred error emission does not become an unhandled 'error' event.
          setImmediate(done);
          return;
        }
        done();
      });
    } catch {
      done();
    }
  });
}

async function exitAfterFlush(code) {
  await Promise.all([flushStream(process.stdout), flushStream(process.stderr)]);
  process.exit(typeof code === 'number' ? code : 0);
}

function splitStoryOutcome(rows, code, { scenarioOnly, lint, scope, names }) {
  const omitted = row => [...new Set((row.not_checked ?? []).map(item => {
    const id = item.criterion_id ?? item;
    return names[id] ?? /^\*\*([a-z0-9-]+)\*\*/.exec(item.text ?? '')?.[1] ?? id;
  }))];
  const partial = row => scope.has(row.test) || row.partial_story === true || omitted(row).length > 0;
  const partialStory = rows.some(partial);
  if (!scenarioOnly && !partialStory) return null;

  const anyFailed = rows.some(row => row.state === 'failed' || row.checks?.failed > 0
    || row.failed_checks?.length > 0);
  const allChecksPassed = rows.length > 0 && rows.every(row =>
    row.checks?.total > 0 && row.checks.passed === row.checks.total);
  const emptyPass = code === 0 && !lint && !allChecksPassed;
  const coverageExit = code === 5 && rows.some(row =>
    (row.note?.code ?? row.reason?.code) === 'criteria-not-checked');
  const strict = !scenarioOnly && partialStory && !anyFailed && !emptyPass
    && (code === 0 || coverageExit);
  const omission = [...new Set(rows.flatMap(omitted))];
  const detail = omission.length ? `omitted: ${omission.join(', ')}` : 'unselected sibling scenarios not run';
  const statuses = rows.map(row => ({
    partial_story: partial(row),
    omitted_criteria: omitted(row),
  }));

  let summary, guidance = null;
  if (anyFailed || emptyPass) {
    if (code === 0) code = 1;
    summary = 'Scenario checks failed.';
  } else if (strict) {
    code = 5;
    guidance = 'Run the full Story or pass --scenario-only to run this file alone.';
    summary = `Incomplete Story (${detail}); run the full Story or pass --scenario-only.`;
  } else if (code !== 0) {
    summary = 'Check did not complete.';
  } else {
    summary = partialStory
      ? `Scenario passed (Story partial; ${detail})`
      : 'Story passed (scenario-only mode; cache and verification records skipped)';
  }
  const scenarioPassed = code === 0 || (strict && (lint || allChecksPassed));
  return {
    code, summary, statuses, guidance, scenarioPassed, partialStory, omission,
  };
}

async function main() {
  const command = process.argv[2];
  const env = process.env;

  if (command === 'refresh-managed') {
    const spec = resolveRefreshSpec({ env, spec: process.argv[3] || null });
    let result = refreshManagedRuntimeClient({ env, spec });
    // A daily install may hold the lock when a newer server hint arrives.
    const deadline = Date.now() + 120_000;
    while (env.PDD_RUNTIME_CLIENT_HINT_VERSION && result.reason === 'lock-busy'
      && Date.now() < deadline) {
      await new Promise(resolve => setTimeout(resolve, 250));
      result = refreshManagedRuntimeClient({ env, spec });
    }
    if (env.PDD_REFRESH_PRINT_JSON === '1') {
      process.stdout.write(JSON.stringify(result) + '\n');
    }
    return result.ok ? 0 : 1;
  }

  let payload = {};
  if (env.PDD_RUNTIME_PAYLOAD_FD) {
    const fd = Number(env.PDD_RUNTIME_PAYLOAD_FD);
    try {
      payload = JSON.parse(readFileSync(fd, 'utf8'));
    } finally {
      closeSync(fd);
    }
  } else if (env.PDD_RUNTIME_PAYLOAD_STDIN === '1') {
    payload = JSON.parse(readFileSync(0, 'utf8'));
  } else if (env.PDD_RUNTIME_PAYLOAD_FILE) {
    payload = JSON.parse(readFileSync(env.PDD_RUNTIME_PAYLOAD_FILE, 'utf8'));
  } else if (env.PDD_RUNTIME_PAYLOAD) {
    payload = JSON.parse(env.PDD_RUNTIME_PAYLOAD);
  }

  const origReadFileSync = fs.readFileSync;
  let preOverlayAuthoredCounts = measurePreOverlayAuthoredLineCounts(payload.compiled_scenarios, origReadFileSync);
  const authoredLinePort = createAuthoredLineCountPort({
    forwardedCounts: payload.authored_line_counts,
    preOverlayCounts: () => preOverlayAuthoredCounts,
  });
  const scopeEnabledCommand = ['check', 'try', 'call', 'mcp', 'capture-source'].includes(command);
  const scopeBaseCwd = payload.root ?? payload.cwd ?? process.cwd();
  const scopeRoot = scopeEnabledCommand ? (findGitRoot(scopeBaseCwd) ?? scopeBaseCwd) : null;
  let restoreOverlay = () => {};
  let scopeOverlay = { configured: false, policy: null, workspaceAllowedPaths: null, origIo: undefined, refresh: () => {}, cleanup: () => {} };
  let bindingsOverlay = { cleanup: () => {} };

  try {
    restoreOverlay = installCompiledScenarioOverlay(payload.compiled_scenarios, { keepInstalled: command === 'mcp' });
    if (scopeRoot) {
      scopeOverlay = installRuntimeScopeOverlay(scopeRoot);
      bindingsOverlay = installIgnoredBindingsOverlay(scopeRoot);
    }
  const opts = payload?.options ?? {};
  const stateNeedsWrite = (command === 'check' && !(opts['--files'] || opts['--explain-bindings'] || opts['--read']))
    || command === 'try'
    || command === 'call'
    || command === 'mcp';
  const stateQuiet = Boolean(payload?.quiet || opts['--quiet'] || opts['-q'] || !stateNeedsWrite);
  const resolvedState = resolveSandboxStateDir(env, payload?.cwd ?? process.cwd(), {
    needsWrite: stateNeedsWrite,
    quiet: stateQuiet,
    stderr: process.stderr,
  });
  if (!resolvedState.ok) {
    if (command === 'call' && payload?.json) {
      process.stdout.write(JSON.stringify({ ok: false, error: { code: resolvedState.errorCode || 'state_dir_unwritable', message: resolvedState.message } }) + '\n');
    } else {
      process.stderr.write(`${resolvedState.message}\n`);
    }
    return resolvedState.exitCode;
  }
  const runEnv = !env.PDD_STATE_DIR?.trim() && resolvedState.usedFallback
    ? { ...env, PDD_STATE_DIR: resolvedState.stateDir }
    : env;
  const { mod, located } = await loadRuntimeEntry(runEnv);
  const liveLocal = Boolean(payload.options?.['--live-local']);
  const ports = buildHostPorts({
    env: runEnv,
    activeVersion: located.version,
    clientVersion: payload.client_version ?? null,
    liveLocal,
    terminalOutput: payload.terminal_output,
    runtimeMod: mod,
    payloadOptions: payload.options ?? null,
    payloadCwd: payload.cwd ?? process.cwd(),
    payloadTargetLabel: Array.isArray(payload.words) && payload.words[0] ? storyLabel(payload.words[0]) : '',
    runtimeScope: scopeRoot ? { ...scopeOverlay, root: scopeRoot } : null,
    repoMetadata: payload.repo_metadata ?? null,
    authoredLineCount: authoredLinePort.authoredLineCount,
    authoredLineCounts: authoredLinePort.authoredLineCounts,
  });

  if (payload.interpreter_only === true) {
    ports.clientJit = { enabled: false, interpreterOnly: true };
  }

  if (command === 'check') {
    const { '--base': affectedBase, '--no-open': _noOpen, ...options } = payload.options ?? {};
    if (Object.hasOwn(options, '--single-request') && !runtimeSupportsSingleRequest(mod)) {
      process.stderr.write(`${singleRequestUnsupportedMessage(located?.version)}\n`);
      return 5;
    }
    const scope = new Set(payload.partial_story_tests ?? []);
    const names = Object.assign(Object.create(null), payload.criterion_names);
    const scenarioOnly = options['--scenario-only'] === true;
    const readback = Object.hasOwn(options, '--read');
    let savedScenarioOnly = false;
    let lint = options['--lint'] === true;
    let outcomeRows = [];
    let outcome;
    const skipCache = !scenarioOnly && (scope.size > 0 || readback);
    if (skipCache) {
      // The client can open the cache when dispatching an ordinary Check or
      // continuing a saved Check, even when request.cache is false.
      ports.cacheFiles = {
        lstat() { throw new Error('this Check skips the pass cache'); },
      };
    }
    if (scope.size || readback) {
      // The client owns the batch and its location. Keep the sibling membership
      // observed at launch alongside its receipt, since the worktree can change.
      const seen = new Set();
      ports.onUsageReceipt = (_entry, context) => {
        if (!context.batch || !context.store || !context.folder || seen.has(context.batch)) return;
        seen.add(context.batch);
        const path = join(context.folder, 'pdd-split-story.json');
        if (readback) {
          savedScenarioOnly = context.scenarioOnly === true;
          lint = context.intent === 'lint-only';
          const saved = context.store.read(path);
          if (Array.isArray(saved?.partial_tests)) {
            for (const test of saved.partial_tests) scope.add(test);
          }
          if (saved?.criterion_names && typeof saved.criterion_names === 'object') {
            for (const id of Object.keys(names)) delete names[id];
            Object.assign(names, saved.criterion_names);
          }
        } else {
          try { context.store.write(path, { partial_tests: [...scope], criterion_names: names }); }
          catch { ports.stderr.write('Warning: could not save split Story scope.\n'); }
        }
      };
    }
    const exitCodeFor = ports.exitCodeFor;
    ports.exitCodeFor = (rows, ...args) => {
      outcomeRows = rows;
      return exitCodeFor(rows, ...args);
    };
    const reconcile = (rows, code, flagged) =>
      flagged || scope.size
        ? splitStoryOutcome(rows, code, { scenarioOnly: flagged, lint, scope, names })
        : null;
    const decorateReport = report => {
      if (skipCache && Array.isArray(report?.warnings)) {
        report.warnings = report.warnings.filter(warning => !warning.includes('(this Check skips the pass cache)'));
      }
      if (!Array.isArray(report?.rows) || !Number.isInteger(report.exit_code)) return;
      const flagged = scenarioOnly || report.scenario_only === true || savedScenarioOnly;
      if (!flagged && !scope.size) return;
      const rawByTest = new Map(outcomeRows.map(row => [row.test, row]));
      const rows = report.rows.map(row => ({ ...rawByTest.get(row.test), ...row }));
      outcome = reconcile(rows, report.exit_code, flagged);
      if (!outcome) return;
      report.scenario_only = flagged;
      report.partial_story = outcome.partialStory;
      report.scenario_passed = outcome.scenarioPassed;
      report.story_passed = outcome.code === 0 && !outcome.partialStory;
      report.omitted_criteria = outcome.omission;
      report.exit_code = outcome.code;
      if (outcome.guidance) {
        report.guidance = outcome.guidance;
        if (lint && report.lint_state === 'passed') report.lint_state = 'not run';
      }
      report.summary_line = outcome.summary;
      report.rows.forEach((row, index) => Object.assign(row, outcome.statuses[index]));
    };
    const localVerbose = Boolean(options['--verbose'] || options['--details']);
    // `@promptdriven/runtime-client` already emits complete candidate lists for
    // `--explain-bindings` (and complete JSON for `--json`), and rejects `--details`
    // alongside `--explain-bindings` or `--files` with exit 2. Keep `--verbose` /
    // `--details` strictly local to runner output filtering here.
    if (options['--explain-bindings'] || options['--files']) {
      delete options['--verbose'];
      delete options['--details'];
    }
    // The remote lint mode prints its full findings without a client detail flag.
    if (lint && scenarioOnly) delete options['--details'];
    // The client accepts a resolved commit through its affected-plan host port.
    if (affectedBase !== undefined) ports.workflowBaseSha = affectedBase;
    if (options['--json'] || Object.keys(names).length) {
      ports.stdout = namedCriterionOutput(mod, names, options['--json'], ports.stdout, env, decorateReport);
    }
    let filteredStderr = null;
    let filteredStdout = null;
    if (options['--files'] && !options['--explain-bindings'] && !localVerbose) {
      filteredStderr = wrapLineFilteredStream(ports.stderr, line =>
        (isFilesStderrNoiseLine(line) ? null : line));
      ports.stderr = filteredStderr;
    }
    if (options['--explain-bindings'] && !options['--json'] && !localVerbose) {
      filteredStdout = wrapLineFilteredStream(ports.stdout, line =>
        formatExplainBindingLine(line, { verbose: false }));
      ports.stdout = filteredStdout;
    } else if (skipCache && !options['--json']) {
      filteredStdout = wrapLineFilteredStream(ports.stdout, line =>
        line.includes('(this Check skips the pass cache)') ? null : line);
      ports.stdout = filteredStdout;
    }
    let storyRows;
    let measuredRows;
    if (payload.report_story_results || payload.report_measured_checks) {
      const exitFor = ports.exitCodeFor;
      ports.exitCodeFor = (rows, ...args) => {
        if (payload.report_measured_checks) measuredRows = measuredChecks(rows, payload.criterion_names, payload.authored_ids);
        if (payload.report_story_results) storyRows = rows.map(row => ({
          test: row.test,
          state: row.state,
          checks: row.checks,
          all_checks: (row.all_checks ?? []).map(check => ({
            step_id: check.step_id, target: check.target, path: check.path,
            criterion_id: check.criterion_id, passed: check.passed,
          })),
          failed_checks: (row.failed_checks ?? []).map(failure => ({
            step_id: failure.step_id,
            target: failure.target,
            path: failure.path,
            criterion_id: payload.criterion_names?.[failure.criterion_id] ?? failure.criterion_id,
          })),
        }));
        return exitFor(rows, ...args);
      };
    }
    const archGraphPath = typeof payload.arch_graph_path === 'string' && payload.arch_graph_path.trim()
      ? payload.arch_graph_path.trim()
      : undefined;
    const checkPorts = archGraphPath
      ? { ...ports, archGraphFiles: createArchGraphHostFiles(scopeOverlay.origIo) }
      : ports;
    const checkOpts = payload.options ?? {};
    const checkRealCodeBlocked = Boolean(
      checkOpts['--no-jit']
      || checkOpts['--interpreter-only']
      || checkOpts['--live-local']
      || checkOpts['--target'] !== undefined
      || checkOpts['--step'] !== undefined
      || checkOpts['--lf']
      || checkOpts['--journeys']
      || checkOpts['--scenario-only']
      || checkOpts['--lint']
      || checkOpts['--local']
      || checkOpts['--files']
      || checkOpts['--read']
      || checkOpts['--retry'],
    );
    const realCode = checkRealCodeBlocked
      ? undefined
      : sanitizeRealCodeHandoff(payload.real_code, { allowUnverified: false });
    const hostExecutable = typeof payload.host_executable === 'string' && payload.host_executable.trim()
      ? payload.host_executable.trim()
      : (typeof payload.snapshot_executable === 'string' && payload.snapshot_executable.trim()
        ? payload.snapshot_executable.trim()
        : undefined);
    const checkExecuteReal = realCode
      ? createHostExecuteReal({ realCode, hostExecutable, allowUnverified: false, env: runEnv })
      : undefined;
    const effectiveCheckPorts = checkExecuteReal
      ? {
        ...checkPorts,
        executeReal: checkExecuteReal,
        ...(checkPorts.clientJit && typeof checkPorts.clientJit === 'object'
          ? { clientJit: { ...checkPorts.clientJit, executeReal: checkExecuteReal } }
          : {}),
      }
      : checkPorts;
    const readPriorCachedPasses = rootDir => {
      const passes = new Set();
      if (!rootDir) return passes;
      try {
        const cacheFile = join(rootDir, '.pdd', 'cache', 'test', 'stories.json');
        const st = lstatSync(cacheFile);
        if (!st.isFile() || st.size > 1024 * 1024) return passes;
        const parsed = JSON.parse(origReadFileSync(cacheFile, 'utf8'));
        if (parsed?.schema_version !== 1 || !parsed?.stories || typeof parsed.stories !== 'object') return passes;
        for (const [storyKey, entry] of Object.entries(parsed.stories)) {
          if (entry && typeof entry === 'object' && entry.pass && typeof entry.pass === 'object') {
            passes.add(storyKey);
          }
        }
      } catch {
        // Cache is optional; ignore missing or unreadable files.
      }
      return passes;
    };
    const showCacheReasonLine = !options['--json']
      && !lint
      && !options['--files']
      && !options['--explain-bindings']
      && !readback
      && !scenarioOnly
      && !options['--step'];
    const priorCachedPasses = showCacheReasonLine ? readPriorCachedPasses(scopeRoot) : new Set();
    let code;
    try {
      code = await mod.runCheck(
        {
          cwd: payload.cwd ?? process.cwd(),
          words: payload.words ?? [],
          options,
          cache: payload.cache !== false && !scenarioOnly && !readback && !scope.size,
          ...(authoredLinePort.authoredLineCounts ? { authoredLineCounts: authoredLinePort.authoredLineCounts } : {}),
          ...(archGraphPath ? { archGraphPath } : {}),
          ...(realCode ? { realCode } : {}),
          client: {
            version: ports.clientVersion,
            pddVersion: ports.clientVersion,
            runtimeClientVersion: located.version,
          },
        },
        effectiveCheckPorts,
      );
    } finally {
      await checkExecuteReal?.close?.();
      filteredStderr?.flush();
      filteredStdout?.flush();
    }
    if (!options['--json']) {
      outcome = reconcile(outcomeRows, code, scenarioOnly || savedScenarioOnly);
      if (outcome) ports.stdout.write(`${outcome.summary}\n`);
      if (showCacheReasonLine && Array.isArray(outcomeRows) && outcomeRows.length > 0) {
        const byStory = new Map();
        for (const row of outcomeRows) {
          const key = row?.story_path ?? row?.story ?? row?.test;
          if (!key) continue;
          if (!byStory.has(key)) byStory.set(key, []);
          byStory.get(key).push(row);
        }
        let reusedStories = 0;
        let rerunStories = 0;
        const reasons = new Set();
        const forcedFresh = Boolean(options['--fresh'] || options['--cache-clear']);
        const ciActive = Boolean(runEnv.CI && !['', '0', 'false'].includes(String(runEnv.CI).toLowerCase()));
        for (const [storyKey, rows] of byStory) {
          if (rows.every(r => r?.cached === true)) {
            reusedStories += 1;
            continue;
          }
          if (rows.some(r => !r?.cached && !r?.unsent)) {
            rerunStories += 1;
            if (forcedFresh) {
              reasons.add('--fresh/--cache-clear');
            } else {
              const explicit = rows
                .map(r => (typeof r?.cache_reason === 'string' ? r.cache_reason.trim() : ''))
                .find(Boolean);
              if (explicit) {
                reasons.add(explicit.replace(/^runs again:\s*/i, ''));
              } else if (ciActive && priorCachedPasses.has(storyKey)) {
                reasons.add('CI mode');
              } else if (priorCachedPasses.has(storyKey)) {
                reasons.add('inputs changed');
              }
            }
          }
        }
        if (reusedStories > 0 || reasons.size > 0) {
          const storyWord = n => (n === 1 ? 'Story' : 'Stories');
          if (reusedStories > 0 && rerunStories === 0) {
            ports.stdout.write(`Cache: ${reusedStories} ${storyWord(reusedStories)} reused from .pdd/cache/test/ (0 AI calls).\n`);
          } else if (reasons.size > 0) {
            ports.stdout.write(`Cache: ${reusedStories} reused, ${rerunStories} rerun (${[...reasons].join('; ')}).\n`);
          } else {
            ports.stdout.write(`Cache: ${reusedStories} reused, ${rerunStories} rerun (no cached pass).\n`);
          }
        }
      }
    } else if (!outcome && scenarioOnly) {
      const report = { exit_code: code, rows: [] };
      decorateReport(report);
      process.stdout.write(JSON.stringify(report) + '\n');
    }
    // A formatter may add context, but it cannot turn a client error into a pass.
    if (code === 0 && outcome) code = outcome.code;
    if (code === 0 && !scenarioOnly && !readback && !lint && typeof payload.verification_receipt === 'string') {
      const passedTests = outcomeRows
        .filter(row => row.state === 'passed' && !row.unsent && !row.diagnostic_subset
          && !row.partial_story && !row.not_checked?.length && !scope.has(row.test)
          && row.checks?.total > 0 && row.checks.passed === row.checks.total)
        .map(row => row.test);
      if (passedTests.length) {
        try { writeFileSync(payload.verification_receipt, JSON.stringify(passedTests)); }
        catch { process.stderr.write('Warning: could not collect verification evidence for this check.\n'); }
      }
    }
    if (code === 1 && !scenarioOnly && !readback && !lint && typeof payload.failed_stories_receipt === 'string') {
      const failedTests = [...new Set(
        outcomeRows
          .filter(row => row?.state === 'failed' && typeof row.test === 'string')
          .map(row => row.test),
      )];
      const failedStories = [...new Set(
        outcomeRows
          .filter(row => row?.state === 'failed' && typeof row.story_path === 'string')
          .map(row => row.story_path),
      )];
      if (failedTests.length || failedStories.length) {
        try {
          writeFileSync(
            payload.failed_stories_receipt,
            JSON.stringify({ tests: failedTests, stories: failedStories }),
          );
        } catch {
          // Best-effort failure cache invalidation receipt.
        }
      }
    }
    if (storyRows) process.stderr.write(`pdd: internal Story results ${JSON.stringify(storyRows)}\n`);
    if (measuredRows) process.stderr.write(`pdd: internal measured checks ${stringifyExact(measuredRows)}\n`);
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'request') {
    const code = await runRequestLookup({ mod, located, payload, env: runEnv });
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'call') {
    const root = findGitRoot(payload.cwd ?? process.cwd()) ?? (payload.cwd ?? process.cwd());
    const code = await runHeadlessCall({
      mod,
      located,
      payload: { ...payload, root },
      ports,
      env: runEnv,
    });
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'try') {
    const root = findGitRoot(payload.cwd ?? process.cwd()) ?? (payload.cwd ?? process.cwd());
    const managedServe = prepareManagedServeRun({
      mod,
      located,
      payload: { ...payload, root },
      ports,
      env: runEnv,
    });
    if (!managedServe.ok) {
      (ports.stderr ?? process.stderr).write(`${managedServe.message}\n`);
      return managedServe.exitCode;
    }
    if (!managedServe.managed) {
      const plainUiCode = await maybeServePlainUiTry({
        mod,
        located,
        payload: { ...payload, root },
        ports,
        env: runEnv,
      });
      if (plainUiCode !== null) {
        return typeof plainUiCode === 'number' ? plainUiCode : 0;
      }
    }
    const rawTryOpts = payload.options ?? {};
    const effectiveOptions = managedServe.options ?? rawTryOpts;
    const effectivePorts = managedServe.ports ?? ports;
    const nonInteractiveHost = hasNonInteractiveEnv(runEnv) && !hasExplicitInteractiveOption(effectiveOptions);
    const nonInteractiveTry = nonInteractiveHost || effectiveOptions['--no-wait'] === true;
    // Reporting the parent's TTY must not implicitly start an agent on captured output,
    // nor in headless/CI/agent environments unless explicit --interactive/--wait/--shell is set.
    if ((!process.stdout.isTTY || nonInteractiveTry) && effectiveOptions['--agent'] === undefined) {
      effectivePorts.agentBridge = false;
    }
    if (nonInteractiveTry) {
      effectivePorts.interactive = false;
    } else if (hasExplicitInteractiveOption(effectiveOptions)) {
      effectivePorts.interactive = true;
    }
    const forwardedTryOpts = (!managedServe.managed && shouldAutoForwardNoWait(payload.words ?? [], effectiveOptions, runEnv))
      ? { ...effectiveOptions, '--no-wait': true }
      : effectiveOptions;
    const websiteClose = typeof effectivePorts.fetch === 'function' ? watchTryClosedFromWebsite(effectivePorts.fetch) : null;
    if (websiteClose) effectivePorts.fetch = websiteClose.fetch;
    const archGraphPath = typeof payload.arch_graph_path === 'string' && payload.arch_graph_path.trim()
      ? payload.arch_graph_path.trim()
      : undefined;
    const tryPorts = archGraphPath
      ? { ...effectivePorts, archGraphFiles: createArchGraphHostFiles(scopeOverlay.origIo) }
      : effectivePorts;
    const tryRealCodeBlocked = Boolean(
      forwardedTryOpts['--no-jit']
      || forwardedTryOpts['--interpreter-only']
      || forwardedTryOpts['--live-local']
      || managedServe.managed
      || rawTryOpts['--host-mode'] !== undefined
      || rawTryOpts['--surfaces'] !== undefined
      || forwardedTryOpts['--target'] !== undefined
      || forwardedTryOpts['--stop']
      || forwardedTryOpts['--save-last'],
    );
    const allowUnverified = payload.real_code_dev === true && !isCiEnv(runEnv) && !forwardedTryOpts['--ci'];
    const realCode = tryRealCodeBlocked
      ? undefined
      : sanitizeRealCodeHandoff(payload.real_code, { allowUnverified });
    const hostExecutable = typeof payload.host_executable === 'string' && payload.host_executable.trim()
      ? payload.host_executable.trim()
      : (typeof payload.snapshot_executable === 'string' && payload.snapshot_executable.trim()
        ? payload.snapshot_executable.trim()
        : undefined);
    const tryExecuteReal = realCode
      ? createHostExecuteReal({ realCode, hostExecutable, allowUnverified, env: runEnv })
      : undefined;
    const effectiveTryPorts = tryExecuteReal
      ? {
        ...tryPorts,
        executeReal: tryExecuteReal,
        ...(tryPorts.clientJit && typeof tryPorts.clientJit === 'object'
          ? { clientJit: { ...tryPorts.clientJit, executeReal: tryExecuteReal } }
          : {}),
      }
      : tryPorts;
    const rawJitShell = payload.jit_shell && typeof payload.jit_shell === 'object' && !Array.isArray(payload.jit_shell)
      ? payload.jit_shell
      : null;
    const jitShellDoorMarker = typeof rawJitShell?.door_marker_path === 'string' && rawJitShell.door_marker_path.trim()
      ? rawJitShell.door_marker_path.trim()
      : null;
    const tryEnv = { ...(effectiveTryPorts.env ?? runEnv) };
    delete tryEnv.PDD_JIT_SHELL_CONTEXT;
    delete tryEnv.PDD_JIT_SHELL_DISABLED;
    let jitShellContextPath = null;
    if (rawJitShell) {
      const jitShellEnabled = rawJitShell.enabled === true
        && !tryRealCodeBlocked
        && typeof rawJitShell.host_executable === 'string'
        && rawJitShell.host_executable.trim().length > 0
        && typeof rawJitShell.root === 'string'
        && rawJitShell.root.trim().length > 0
        && rawJitShell.revisions
        && typeof rawJitShell.revisions === 'object'
        && !Array.isArray(rawJitShell.revisions)
        && Object.keys(rawJitShell.revisions).length > 0;
      if (jitShellEnabled) {
        const ctxCandidate = join(tmpdir(), `pdd-jit-shell-ctx-${randomUUID()}.json`);
        const ctxPayload = {
          enabled: true,
          host_executable: rawJitShell.host_executable.trim(),
          root: rawJitShell.root.trim(),
          interactive: rawJitShell.interactive === true,
          model: typeof rawJitShell.model === 'string' && rawJitShell.model ? rawJitShell.model : null,
          effort: typeof rawJitShell.effort === 'string' && rawJitShell.effort ? rawJitShell.effort : null,
          revisions: rawJitShell.revisions,
          ...(jitShellDoorMarker ? { door_marker_path: jitShellDoorMarker } : {}),
        };
        try {
          const flags = fsConstants.O_WRONLY | fsConstants.O_CREAT | fsConstants.O_EXCL | (fsConstants.O_NOFOLLOW ?? 0);
          const fd = openSync(ctxCandidate, flags, 0o600);
          try {
            writeFileSync(fd, `${JSON.stringify(ctxPayload)}\n`, 'utf8');
          } finally {
            closeSync(fd);
          }
          jitShellContextPath = ctxCandidate;
          tryEnv.PDD_JIT_SHELL_CONTEXT = ctxCandidate;
        } catch {
          tryEnv.PDD_JIT_SHELL_DISABLED = '1';
        }
      } else {
        tryEnv.PDD_JIT_SHELL_DISABLED = '1';
      }
    }
    let markedCliDoor = false;
    const baseStdout = effectiveTryPorts.stdout ?? process.stdout;
    const monitoredStdout = jitShellDoorMarker
      ? new Proxy(baseStdout, {
        get(target, prop) {
          if (prop === 'write') {
            return (chunk, ...rest) => {
              if (!markedCliDoor) {
                const text = typeof chunk === 'string' ? chunk : Buffer.isBuffer(chunk) ? chunk.toString('utf8') : '';
                if (text.includes('Try is ready:')) {
                  markedCliDoor = true;
                  try {
                    const lst = lstatSync(jitShellDoorMarker);
                    if (!lst.isSymbolicLink() && lst.isFile() && lst.nlink === 1) {
                      const flags = fsConstants.O_WRONLY | fsConstants.O_TRUNC | (fsConstants.O_NOFOLLOW ?? 0);
                      const mfd = openSync(jitShellDoorMarker, flags);
                      try {
                        const fst = fstatSync(mfd);
                        if (fst.isFile() && fst.nlink === 1) {
                          writeFileSync(mfd, 'cli-door\n', 'utf8');
                        }
                      } finally {
                        closeSync(mfd);
                      }
                    }
                  } catch {}
                }
              }
              return target.write(chunk, ...rest);
            };
          }
          const value = Reflect.get(target, prop, target);
          return typeof value === 'function' ? value.bind(target) : value;
        },
      })
      : baseStdout;
    const runTryPorts = {
      ...effectiveTryPorts,
      env: tryEnv,
      stdout: monitoredStdout,
    };
    let code;
    try {
      code = await mod.runTry(
        {
          cwd: payload.cwd ?? process.cwd(),
          words: payload.words ?? [],
          options: forwardedTryOpts,
          ...(authoredLinePort.authoredLineCounts ? { authoredLineCounts: authoredLinePort.authoredLineCounts } : {}),
          ...(archGraphPath ? { archGraphPath } : {}),
          ...(realCode ? { realCode } : {}),
          client: {
            version: effectivePorts.clientVersion,
            pddVersion: effectivePorts.clientVersion,
            runtimeClientVersion: located.version,
          },
        },
        runTryPorts,
      );
    } finally {
      await tryExecuteReal?.close?.();
      if (jitShellContextPath) {
        try { unlinkSync(jitShellContextPath); } catch {}
      }
    }
    const closed = Boolean(websiteClose && await websiteClose.closedFromWebsite());
    const result = finishTryExit(code, closed);
    if (result.message) process.stdout.write(result.message);
    return result.code;
  }

  if (command === 'mcp') {
    if (payload.root && payload.compiled_scenarios && typeof mod.parseScenarioJson === 'function') {
      const reload = payload.snapshot_executable && createMcpSnapshotReloader({
        runSnapshot: () => spawnSync(payload.snapshot_executable, ['mcp'], {
          cwd: payload.root, env: { ...runEnv, PDD_INTERNAL_MCP_SNAPSHOT: '1' },
          encoding: 'utf8', maxBuffer: 64 * 1024 * 1024, timeout: 30000,
        }),
        restoreOverlay,
        scopeOverlay: scopeRoot ? scopeOverlay : null,
        origReadFileSync,
        authoredLinePort,
        ports,
        onPreOverlayCounts: counts => { preOverlayAuthoredCounts = counts; },
      });
      ports.stdin = namedCaseInput(mod, payload.compiled_scenarios, process.stdin, reload);
      if (reload && typeof mod.readTryOwner === 'function') {
        // Re-read through the current overlay, retaining the client's drift checks.
        ports.readTryOwner = (...args) => mod.readTryOwner(...args);
      }
      if (typeof mod.applyPendingCaseWithHandoff === 'function' && typeof mod.stringifyScenarioJson === 'function') {
        ports.applyPendingCaseWithHandoff = (input, runtimePorts) =>
          mod.applyPendingCaseWithHandoff(input, { ...runtimePorts, files: namedCaseFiles(mod, payload.root) });
      }
    }
    const code = await mod.runMcp(
      {
        cwd: payload.cwd ?? process.cwd(),
        words: payload.words ?? [],
        env: runEnv,
        client: { version: ports.clientVersion },
      },
      ports,
    );
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'jobs') {
    const code = await mod.runJobs(
      {
        env,
        client: { commands: ['test', 'lint', 'pdd'] },
      },
      { stdout: process.stdout, stderr: process.stderr },
    );
    return typeof code === 'number' ? code : 0;
  }

  if (command === 'saved-evidence') {
    const reply = await mod.savedStoryEvidence(
      {
        root: payload.root,
        comparisonRoot: payload.comparison_root ?? null,
        anyRoot: Boolean(payload.any_root),
        limit: payload.limit ?? null,
      },
      ports,
    );
    process.stdout.write(JSON.stringify(reply) + '\n');
    return 0;
  }

  if (command === 'capture-source') {
    const captureOpts = { ...(Array.isArray(payload.tests) ? { tests: payload.tests } : {}) };
    const captured = typeof ports.captureSource === 'function'
      ? ports.captureSource(payload.root, captureOpts)
      : stripExcludedPromptSvgsFromCapture(mod.captureSource(payload.root, captureOpts, ports));
    process.stdout.write(JSON.stringify({
      sha256: captured.sha256,
      files: (captured.files ?? []).map(f => f.path ?? f),
    }) + '\n');
    return 0;
  }

  process.stderr.write(`Unknown runtime-runner command: ${String(command)}\n`);
  return 2;
  } finally {
    bindingsOverlay.cleanup();
    scopeOverlay.cleanup();
    restoreOverlay();
  }
}

function isSameScriptPath(a, b) {
  if (!a || !b) return false;
  if (resolve(a) === resolve(b)) return true;
  try {
    return realpathSync(a) === realpathSync(b);
  } catch {
    return false;
  }
}

if (isSameScriptPath(process.argv[1], RUNNER_PATH)) {
  const ignoreBrokenPipe = err => {
    if (err?.code === 'EPIPE' || err?.code === 'ERR_STREAM_DESTROYED') return;
    throw err;
  };
  process.stdout.on('error', ignoreBrokenPipe);
  process.stderr.on('error', ignoreBrokenPipe);
  main()
    .then(code => exitAfterFlush(code))
    .catch(async err => {
      const msg = redactHostedString(String(err?.message || err).split('\n')[0]);
      const exitCode = typeof err?.exitCode === 'number' ? err.exitCode : 5;
      if (process.argv[2] === 'call' && process.env.PDD_CALL_JSON_MODE === '1') {
        process.stdout.write(JSON.stringify({
          ok: false,
          error: {
            code: typeof err?.code === 'string' && err.code ? err.code : 'runtime_unavailable',
            message: msg,
          },
        }) + '\n');
      } else {
        process.stderr.write(`${msg}\n`);
      }
      await exitAfterFlush(exitCode);
    });
}
