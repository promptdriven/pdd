// Prompt: prompts/cli/code-binding.prompt.md

export const SUPPORTED_TARGET_KINDS = Object.freeze(['cli', 'http', 'mcp', 'door']);
export const SUPPORTED_PORT_MODES = Object.freeze(['sim', 'real']);

const TARGET_KIND_SET = new Set(SUPPORTED_TARGET_KINDS);
const PORT_MODE_SET = new Set(SUPPORTED_PORT_MODES);
const STRING_SHELL_META_RE = /[;|&<>`$\\'"(){}*?[\]]/;
const ARRAY_SHELL_META_RE = /[;|&<>`$]/;
const PORT_PLACEHOLDER_RE = /\{(?:port|PORT)\}/g;

const isPlainObject = value => value !== null && typeof value === 'object' && !Array.isArray(value);

function hasControlChars(text, { allowTab = false } = {}) {
  for (let i = 0; i < text.length; i++) {
    const code = text.charCodeAt(i);
    if (allowTab && code === 0x09) continue;
    if (code < 0x20 || code === 0x7f) return true;
  }
  return false;
}

export function validateCommandSpec(command, { allowPortPlaceholder = false } = {}) {
  if (typeof command === 'string') {
    const trimmed = command.trim();
    if (!trimmed) return { ok: false, reason: 'Command must be a non-empty string or argv array.' };
    if (hasControlChars(command, { allowTab: true })) {
      return { ok: false, reason: 'Command contains disallowed control or newline characters.' };
    }
    const scrubbed = allowPortPlaceholder ? trimmed.replace(PORT_PLACEHOLDER_RE, '') : trimmed;
    if (STRING_SHELL_META_RE.test(scrubbed)) {
      return { ok: false, reason: 'Command contains disallowed shell metacharacters or quotes.' };
    }
    return { ok: true, words: trimmed.split(/\s+/) };
  }
  if (Array.isArray(command)) {
    if (!command.length) return { ok: false, reason: 'Command argv array must not be empty.' };
    const words = [];
    for (const part of command) {
      if (typeof part !== 'string' || !part.length) {
        return { ok: false, reason: 'Command argv entries must be non-empty strings.' };
      }
      if (hasControlChars(part)) {
        return { ok: false, reason: 'Command argv contains disallowed control, NUL, or newline characters.' };
      }
      if (ARRAY_SHELL_META_RE.test(part)) {
        return { ok: false, reason: 'Command argv contains disallowed shell metacharacters.' };
      }
      const scrubbed = allowPortPlaceholder ? part.replace(PORT_PLACEHOLDER_RE, '') : part;
      if (scrubbed.includes('{') || scrubbed.includes('}')) {
        return { ok: false, reason: 'Command argv contains unsupported brace placeholders.' };
      }
      words.push(part);
    }
    return { ok: true, words };
  }
  return { ok: false, reason: 'Command must be a string or non-empty argv array.' };
}

export function validateTargetUrl(rawUrl) {
  if (typeof rawUrl !== 'string' || !rawUrl.trim() || /\s/.test(rawUrl) || hasControlChars(rawUrl)) {
    return { ok: false, reason: 'HTTP target url must be a valid http:// or https:// URL without whitespace or control characters.' };
  }
  let parsed;
  try {
    parsed = new URL(rawUrl);
  } catch {
    return { ok: false, reason: 'HTTP target url is not a valid URL.' };
  }
  if (parsed.protocol !== 'http:' && parsed.protocol !== 'https:') {
    return { ok: false, reason: 'HTTP target url must use http: or https:.' };
  }
  if (parsed.username || parsed.password) {
    return { ok: false, reason: 'HTTP target url must not embed credentials.' };
  }
  if (!parsed.hostname) {
    return { ok: false, reason: 'HTTP target url must include a hostname.' };
  }
  const basePath = parsed.pathname === '/' ? '' : parsed.pathname.replace(/\/+$/, '');
  return { ok: true, url: `${parsed.origin}${basePath}` };
}

function validateStringMap(raw, label, { disallowEqualsInKey = false } = {}) {
  if (raw === undefined) return { ok: true, value: {} };
  if (!isPlainObject(raw)) return { ok: false, reason: `${label} must be a plain object of strings.` };
  const out = {};
  for (const [key, value] of Object.entries(raw)) {
    if (!key || hasControlChars(key) || (disallowEqualsInKey && key.includes('='))) {
      return { ok: false, reason: `${label} key "${key}" is invalid.` };
    }
    if (typeof value !== 'string' || hasControlChars(value)) {
      return { ok: false, reason: `${label} value for "${key}" must be a string without control characters.` };
    }
    out[key] = value;
  }
  return { ok: true, value: out };
}

function validateTimeout(raw, label, { min = 100, max = 600_000 } = {}) {
  if (raw === undefined) return { ok: true, value: null };
  if (!Number.isSafeInteger(raw) || raw < min || raw > max) {
    return { ok: false, reason: `${label} must be an integer between ${min} and ${max}.` };
  }
  return { ok: true, value: raw };
}

export function normalizeBindingSpec(raw, { defaultKind = null } = {}) {
  if ((typeof raw === 'string' || Array.isArray(raw)) && defaultKind === 'cli') {
    const cmd = validateCommandSpec(raw, { allowPortPlaceholder: false });
    if (!cmd.ok) return cmd;
    return {
      ok: true,
      binding: {
        kind: 'cli',
        command: cmd.words,
        url: null,
        ready: null,
        ready_timeout_ms: null,
        headers: {},
        tool: null,
        env: {},
        ports: null,
        timeout_ms: null,
      },
    };
  }
  if (!isPlainObject(raw)) {
    return { ok: false, reason: 'Target binding must be an object with kind ("cli", "http", "mcp", or "door").' };
  }
  const kind = raw.kind;
  if (typeof kind !== 'string' || !TARGET_KIND_SET.has(kind)) {
    return { ok: false, reason: `Unsupported target kind "${String(kind)}". Expected cli, http, mcp, or door.` };
  }
  let ports = null;
  if (raw.ports !== undefined) {
    if (typeof raw.ports !== 'string' || !PORT_MODE_SET.has(raw.ports)) {
      return { ok: false, reason: `Unsupported ports mode "${String(raw.ports)}". Expected "sim" or "real".` };
    }
    ports = raw.ports;
  }
  const envCheck = validateStringMap(raw.env, 'env', { disallowEqualsInKey: true });
  if (!envCheck.ok) return envCheck;
  const timeoutCheck = validateTimeout(raw.timeout_ms, 'timeout_ms');
  if (!timeoutCheck.ok) return timeoutCheck;
  const readyTimeoutCheck = validateTimeout(raw.ready_timeout_ms, 'ready_timeout_ms', { min: 100, max: 120_000 });
  if (!readyTimeoutCheck.ok) return readyTimeoutCheck;
  const headersCheck = validateStringMap(raw.headers, 'headers');
  if (!headersCheck.ok) return headersCheck;

  let command = null;
  let url = null;
  let ready = null;
  let tool = null;

  if (kind === 'http') {
    const hasCommand = raw.command !== undefined && raw.command !== null;
    const hasUrl = raw.url !== undefined && raw.url !== null;
    if (hasCommand && hasUrl) {
      return { ok: false, reason: 'HTTP target must specify either command or url, not both.' };
    }
    if (!hasCommand && !hasUrl) {
      return { ok: false, reason: 'HTTP target must specify command (managed server) or url (pre-running server).' };
    }
    if (hasCommand) {
      const cmd = validateCommandSpec(raw.command, { allowPortPlaceholder: true });
      if (!cmd.ok) return cmd;
      command = cmd.words;
    } else {
      const urlCheck = validateTargetUrl(raw.url);
      if (!urlCheck.ok) return urlCheck;
      url = urlCheck.url;
    }
    if (raw.ready !== undefined && raw.ready !== null) {
      if (typeof raw.ready !== 'string' || !raw.ready.startsWith('/') || /\s/.test(raw.ready) || hasControlChars(raw.ready)) {
        return { ok: false, reason: 'HTTP ready path must start with "/" and contain no whitespace or control characters.' };
      }
      ready = raw.ready;
    }
  } else {
    if (raw.url !== undefined && raw.url !== null) {
      return { ok: false, reason: `${kind} target does not support url.` };
    }
    const cmd = validateCommandSpec(raw.command, { allowPortPlaceholder: false });
    if (!cmd.ok) return cmd;
    command = cmd.words;
    if (kind === 'mcp' && raw.tool !== undefined && raw.tool !== null) {
      if (typeof raw.tool !== 'string' || !raw.tool.trim() || hasControlChars(raw.tool)) {
        return { ok: false, reason: 'MCP tool name must be a non-empty string without control characters.' };
      }
      tool = raw.tool.trim();
    }
  }

  return {
    ok: true,
    binding: {
      kind,
      command,
      url,
      ready,
      ready_timeout_ms: readyTimeoutCheck.value,
      headers: headersCheck.value,
      tool,
      env: envCheck.value,
      ports,
      timeout_ms: timeoutCheck.value,
    },
  };
}

function globToRegex(pattern) {
  let out = '^';
  for (let i = 0; i < pattern.length; i++) {
    const ch = pattern[i];
    if (ch === '*') {
      if (pattern[i + 1] === '*') {
        out += '.*';
        i++;
      } else {
        out += '[^/]*';
      }
    } else {
      out += ch.replace(/[.+?^${}()|[\]\\]/g, '\\$&');
    }
  }
  out += '$';
  return new RegExp(out);
}

function matchPatternEntry(map, entryPath) {
  if (!isPlainObject(map)) return null;
  if (Object.hasOwn(map, entryPath)) return { pattern: entryPath, raw: map[entryPath] };
  const matches = [];
  for (const [pattern, raw] of Object.entries(map)) {
    if (!pattern.includes('*')) continue;
    const isCatchAll = pattern === '*';
    const matched = isCatchAll || globToRegex(pattern).test(entryPath);
    if (!matched) continue;
    const starIndex = pattern.indexOf('*');
    const literalPrefix = starIndex >= 0 ? starIndex : pattern.length;
    const literalLength = pattern.replaceAll('*', '').length;
    matches.push({ pattern, raw, isCatchAll, literalPrefix, literalLength });
  }
  if (!matches.length) return null;
  matches.sort((a, b) => {
    if (a.isCatchAll !== b.isCatchAll) return a.isCatchAll ? 1 : -1;
    if (a.literalPrefix !== b.literalPrefix) return b.literalPrefix - a.literalPrefix;
    if (a.literalLength !== b.literalLength) return b.literalLength - a.literalLength;
    return a.pattern < b.pattern ? -1 : a.pattern > b.pattern ? 1 : 0;
  });
  return { pattern: matches[0].pattern, raw: matches[0].raw };
}

export function loadCodeConfig(source, visible) {
  if (!visible || !visible.has('pdd.json')) {
    return { present: false, valid: true, targets: {}, entries: {}, commands: {}, error: null };
  }
  try {
    const parsed = JSON.parse(source.read({ path: 'pdd.json' }).content.toString('utf8'));
    if (!isPlainObject(parsed)) {
      return { present: true, valid: false, targets: {}, entries: {}, commands: {}, error: 'pdd.json root must be an object.' };
    }
    const code = parsed.code;
    if (code === undefined) {
      return { present: true, valid: true, targets: {}, entries: {}, commands: {}, error: null };
    }
    if (!isPlainObject(code)) {
      return { present: true, valid: false, targets: {}, entries: {}, commands: {}, error: 'pdd.json "code" must be an object.' };
    }
    return {
      present: true,
      valid: true,
      targets: isPlainObject(code.targets) ? code.targets : {},
      entries: isPlainObject(code.entries) ? code.entries : {},
      commands: isPlainObject(code.commands) ? code.commands : {},
      error: null,
    };
  } catch (err) {
    return { present: true, valid: false, targets: {}, entries: {}, commands: {}, error: err?.message ?? 'Invalid pdd.json.' };
  }
}

export function resolveCodeBinding({ entryPath, entry = null, codeConfig = null } = {}) {
  const hasInterfaceEntry = isPlainObject(entry);
  if (hasInterfaceEntry && entry.implementation !== undefined && entry.implementation !== null) {
    const normalized = normalizeBindingSpec(entry.implementation);
    if (!normalized.ok) return { binding: null, source: 'interface', error: normalized.reason };
    return { binding: normalized.binding, source: 'interface', error: null };
  }

  const config = codeConfig ?? { targets: {}, entries: {}, commands: {} };
  const fromTargets = matchPatternEntry(config.targets, entryPath);
  if (fromTargets) {
    const normalized = normalizeBindingSpec(fromTargets.raw);
    if (!normalized.ok) return { binding: null, source: 'targets', error: normalized.reason };
    return { binding: normalized.binding, source: 'targets', error: null };
  }

  const fromEntries = matchPatternEntry(config.entries, entryPath);
  if (fromEntries) {
    const normalized = normalizeBindingSpec(fromEntries.raw);
    if (!normalized.ok) return { binding: null, source: 'entries', error: normalized.reason };
    return { binding: normalized.binding, source: 'entries', error: null };
  }

  // Embedded Runtime interfaces keep interface authority over code.commands (#3641).
  if (!hasInterfaceEntry) {
    const fromCommands = matchPatternEntry(config.commands, entryPath);
    if (fromCommands) {
      const normalized = normalizeBindingSpec(fromCommands.raw, { defaultKind: 'cli' });
      if (!normalized.ok) return { binding: null, source: 'commands', error: normalized.reason };
      return { binding: normalized.binding, source: 'commands', error: null };
    }
  }

  return { binding: null, source: null, error: null };
}
