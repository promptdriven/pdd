// Prompt: prompts/cli/ai-lint.prompt.md

// Unified Layer-0 AI provider/account resolver shared across `pdd lint --ai` and other read-only AI callers.
// Supports personal CLIs (`codex`, `claude`, `gemini`), PDD Cloud pools (`pdd-codex`, `pdd-claude`),
// custom entries from `~/.config/pdd/agents.json`, and deterministic zero-network auto-detection.
import * as nativeFs from 'node:fs';
import { delimiter, join } from 'node:path';
import { loadAgentDefinitions } from '../agent-config.mjs';
import { readJsonObjectQuiet } from './atomic-fs.mjs';
import { resolvePddStateBase } from './state-dir.mjs';

export const KNOWN_PROVIDER_CHOICES = Object.freeze(['auto', 'codex', 'claude', 'gemini', 'pdd-codex', 'pdd-claude']);
const PERSONAL_PROVIDERS = Object.freeze(['codex', 'claude', 'gemini']);
const CLOUD_POOL_MAP = Object.freeze({ 'pdd-codex': 'codex', 'pdd-claude': 'claude' });
const CLOUD_PROVIDERS = Object.freeze(['codex', 'claude', 'agy']);

export function isExecutableOnPath(command, env = process.env, ports = {}) {
  if (typeof ports.hasExecutable === 'function') return Boolean(ports.hasExecutable(command, env));
  if (typeof command !== 'string' || !command.trim()) return false;
  const fs = ports.fs ?? nativeFs;
  const checkFile = candidate => {
    try {
      const st = fs.statSync(candidate);
      if (!st.isFile()) return false;
      fs.accessSync(candidate, fs.constants.X_OK);
      return true;
    } catch {
      return false;
    }
  };
  if (command.includes('/') || command.includes('\\')) return checkFile(command);
  const pathVal = typeof env?.PATH === 'string' ? env.PATH : '';
  if (!pathVal) return false;
  const exts = process.platform === 'win32'
    ? (typeof env?.PATHEXT === 'string' ? env.PATHEXT.split(';').filter(Boolean) : ['.EXE', '.CMD', '.BAT'])
    : [''];
  for (const dir of pathVal.split(delimiter).filter(Boolean)) {
    for (const ext of exts) {
      if (checkFile(join(dir, `${command}${ext}`))) return true;
    }
  }
  return false;
}

export function isCloudPoolEnrolled(provider, env = process.env, ports = {}) {
  if (!CLOUD_PROVIDERS.includes(provider)) return false;
  if (typeof ports.isCloudAccountsActive === 'function') {
    return Boolean(ports.isCloudAccountsActive({ env, provider }));
  }
  const fs = ports.fs ?? nativeFs;
  const statePath = join(resolvePddStateBase(env), 'accounts-state.json');
  const raw = readJsonObjectQuiet(fs, statePath);
  if (!raw || raw.enrolled !== true) return false;
  if (Array.isArray(raw.providers) && raw.providers.includes(provider)) return true;
  if (raw.active && typeof raw.active === 'object' && !Array.isArray(raw.active)) {
    const entry = raw.active[provider];
    if (entry && typeof entry === 'object' && typeof entry.account_id === 'string' && entry.account_id) return true;
  }
  return false;
}

function detectHostSessionProvider(env = {}) {
  const keys = Object.keys(env ?? {});
  if (
    (typeof env?.CLAUDECODE === 'string' && env.CLAUDECODE.trim())
    || keys.some(k => /^CLAUDE_CODE_/i.test(k) && typeof env[k] === 'string' && env[k].trim())
  ) {
    return 'claude';
  }
  if (
    (typeof env?.CODEX_THREAD_ID === 'string' && env.CODEX_THREAD_ID.trim())
    || keys.some(k => /^CODEX_SANDBOX/i.test(k) && typeof env[k] === 'string' && env[k].trim())
  ) {
    return 'codex';
  }
  if (keys.some(k => /^GEMINI_CLI_SESSION/i.test(k) && typeof env[k] === 'string' && env[k].trim())) {
    return 'gemini';
  }
  return null;
}

function lookupCustomAgent(rawName, { cwd, env, ports }) {
  let defs = [];
  try {
    defs = typeof ports.loadAgentDefinitions === 'function'
      ? ports.loadAgentDefinitions({ cwd, env })
      : loadAgentDefinitions({ cwd, env });
  } catch {
    return null;
  }
  const customDefs = defs.filter(d => typeof d?.id === 'string' && d.id.startsWith('custom-'));
  const exact = customDefs.find(d => d.name === rawName);
  if (exact) return exact;
  const lower = rawName.toLowerCase();
  const ciMatches = customDefs.filter(d => d.name.toLowerCase() === lower);
  return ciMatches.length === 1 ? ciMatches[0] : null;
}

/**
 * Resolve the AI CLI provider, billing mode (`personal` | `cloud`), command, and optional custom definition.
 * Never throws on missing binaries; returns `{ ok: true, available: false, ... }` for friendly unavailable output
 * and `{ ok: false, invalid: true, error }` only for unsupported explicit values (exit 2).
 */
export function resolveAiProvider({ requested = null, env = process.env, cwd = process.cwd() } = {}, ports = {}) {
  const skipBinaryCheck = ports.skipBinaryCheck === true;
  const hasBin = cmd => skipBinaryCheck || isExecutableOnPath(cmd, env, ports);
  const cloudEnrolled = kind => isCloudPoolEnrolled(kind, env, ports);

  const explicitFlag = typeof requested === 'string' && requested.trim() ? requested.trim() : null;
  const envDefault = !explicitFlag
    ? (typeof env?.PDD_AI_LINT_PROVIDER === 'string' && env.PDD_AI_LINT_PROVIDER.trim()
      ? env.PDD_AI_LINT_PROVIDER.trim()
      : (typeof env?.PDD_LINT_AGENT === 'string' && env.PDD_LINT_AGENT.trim() ? env.PDD_LINT_AGENT.trim() : null))
    : null;
  const chosenRaw = explicitFlag ?? envDefault ?? 'auto';
  const chosenLower = chosenRaw.toLowerCase();

  // 1. Explicit personal CLI: codex | claude | gemini
  if (PERSONAL_PROVIDERS.includes(chosenLower)) {
    if (!hasBin(chosenLower)) {
      return {
        ok: true,
        available: false,
        reason: 'cli_not_installed',
        label: chosenLower,
        provider: chosenLower,
        command: chosenLower,
        mode: 'personal',
        useCloud: false,
        definition: null,
        error: `AI CLI "${chosenLower}" was not found on PATH. Install "${chosenLower}" or choose another tool with --provider.`,
      };
    }
    return {
      ok: true,
      available: true,
      label: chosenLower,
      provider: chosenLower,
      command: chosenLower,
      mode: 'personal',
      useCloud: false,
      definition: null,
    };
  }

  // 2. Explicit PDD Cloud pool: pdd-codex | pdd-claude
  if (Object.hasOwn(CLOUD_POOL_MAP, chosenLower)) {
    const kind = CLOUD_POOL_MAP[chosenLower];
    if (!cloudEnrolled(kind) && !ports.assumeCloudEnrolled) {
      return {
        ok: true,
        available: false,
        reason: 'cloud_not_enrolled',
        label: chosenLower,
        provider: kind,
        command: kind,
        mode: 'cloud',
        useCloud: true,
        definition: null,
        error: `${chosenLower} requires an enrolled PDD Cloud ${kind} account. Run \`pdd accounts\` to sign in, or pass \`--provider ${kind}\` for your personal login.`,
      };
    }
    if (!hasBin(kind)) {
      return {
        ok: true,
        available: false,
        reason: 'cli_not_installed',
        label: chosenLower,
        provider: kind,
        command: kind,
        mode: 'cloud',
        useCloud: true,
        definition: null,
        error: `${chosenLower} requires "${kind}" on PATH. Install "${kind}" or choose another tool with --provider.`,
      };
    }
    return {
      ok: true,
      available: true,
      label: chosenLower,
      provider: kind,
      command: kind,
      mode: 'cloud',
      useCloud: true,
      definition: null,
    };
  }

  // 3. Auto-detection
  if (chosenLower === 'auto') {
    const hostKind = detectHostSessionProvider(env);
    if (hostKind && hasBin(hostKind)) {
      if (CLOUD_PROVIDERS.includes(hostKind) && cloudEnrolled(hostKind)) {
        return {
          ok: true,
          available: true,
          label: `pdd-${hostKind}`,
          provider: hostKind,
          command: hostKind,
          mode: 'cloud',
          useCloud: true,
          definition: null,
          source: 'host-session-cloud',
        };
      }
      return {
        ok: true,
        available: true,
        label: hostKind,
        provider: hostKind,
        command: hostKind,
        mode: 'personal',
        useCloud: false,
        definition: null,
        source: 'host-session',
      };
    }

    for (const kind of Object.values(CLOUD_POOL_MAP)) {
      if (cloudEnrolled(kind) && hasBin(kind)) {
        return {
          ok: true,
          available: true,
          label: `pdd-${kind}`,
          provider: kind,
          command: kind,
          mode: 'cloud',
          useCloud: true,
          definition: null,
          source: 'cloud-pool',
        };
      }
    }

    for (const kind of PERSONAL_PROVIDERS) {
      if (hasBin(kind)) {
        return {
          ok: true,
          available: true,
          label: kind,
          provider: kind,
          command: kind,
          mode: 'personal',
          useCloud: false,
          definition: null,
          source: 'path-personal',
        };
      }
    }

    return {
      ok: true,
      available: false,
      reason: 'no_cli_found',
      label: 'auto',
      provider: null,
      command: null,
      mode: null,
      useCloud: false,
      definition: null,
      error: 'no supported AI CLI found on PATH (checked: pdd-codex, pdd-claude, codex, claude, gemini). Install Codex, Claude Code, or Gemini CLI, or run offline `pdd lint`.',
    };
  }

  // 4. Custom entry from ~/.config/pdd/agents.json
  const custom = lookupCustomAgent(chosenRaw, { cwd, env, ports });
  if (custom) {
    if (!PERSONAL_PROVIDERS.includes(custom.kind)) {
      return {
        ok: true,
        available: false,
        reason: 'unsupported_provider',
        label: custom.name,
        provider: null,
        command: custom.command ?? null,
        mode: 'personal',
        useCloud: false,
        definition: custom,
        error: `Configured agent "${custom.name}" uses kind "${custom.kind}", which is not supported for read-only AI lint (supported: ${PERSONAL_PROVIDERS.join(', ')}).`,
      };
    }
    if (!hasBin(custom.command)) {
      return {
        ok: true,
        available: false,
        reason: 'cli_not_installed',
        label: custom.name,
        provider: custom.kind,
        command: custom.command,
        mode: 'personal',
        useCloud: false,
        definition: custom,
        error: `Configured agent "${custom.name}" command "${custom.command}" was not found or is not executable.`,
      };
    }
    return {
      ok: true,
      available: true,
      label: custom.name,
      provider: custom.kind,
      command: custom.command,
      mode: 'personal',
      useCloud: false,
      definition: custom,
      source: 'agents-config',
    };
  }

  return {
    ok: false,
    invalid: true,
    error: `Unsupported --provider value "${chosenRaw}". Choose one of: ${KNOWN_PROVIDER_CHOICES.join(', ')}, or an entry from ~/.config/pdd/agents.json.`,
  };
}
