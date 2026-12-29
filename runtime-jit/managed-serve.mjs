// Prompt: prompts/cli/runtime-seam.prompt.md

import {
  closeSync,
  constants as fsConstants,
  fstatSync,
  lstatSync,
  openSync,
  readSync,
} from 'node:fs';
import { isAbsolute, join, parse as parsePath, sep } from 'node:path';

export const VALID_HOST_MODES = Object.freeze(['mcp-app', 'web', 'embed']);
export const TRUSTED_HOST_CONFIG_ENV = 'PDD_TRUSTED_HOST_CONFIG';
export const TRUSTED_HOST_CONFIG_FILE_ENV = 'PDD_TRUSTED_HOST_CONFIG_FILE';
export const MAX_TRUSTED_HOST_CONFIG_BYTES = 1 * 1024 * 1024;
export const MAX_INTERCEPTED_BODY_BYTES = 16 * 1024 * 1024;

const IDENTIFIER_RE = /^[A-Za-z0-9_][A-Za-z0-9_.:-]{0,127}$/;
const SURFACE_ID_RE = /^[A-Za-z0-9][A-Za-z0-9._-]{0,127}$/;
const STABLE_SEMVER_RE = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/;
const LITERAL_ORIGIN_RE = /^https?:\/\/(?:[a-z0-9.-]+|\[[a-f0-9:.]+\])(?::\d+)?\/?$/i;
const NAV_PATH_RE = /^\/(?:[a-z0-9._~-]+\/)*[a-z0-9._~-]+\/?$/i;

const INCOMPATIBLE_MANAGED_SERVE_FLAGS = Object.freeze([
  '--stop',
  '--no-wait',
  '--cli',
  '--shell',
  '--save-last',
  '--page',
  '--tab',
  '--agent',
  '--direct',
  '--ports',
  '--product',
  '--data',
  '--show-data',
  '--quiet',
  '-q',
  '--live-local',
  '--sandbox',
  '--real',
  '--agent-sandbox',
  '--command-manifest',
  '--allow-live-writes',
  '--dangerously-skip-permissions',
  '--unsafe-no-sandbox',
]);

function isPlainObject(value) {
  if (value === null || typeof value !== 'object' || Array.isArray(value)) return false;
  const proto = Object.getPrototypeOf(value);
  return proto === Object.prototype || proto === null;
}

function isIdentifier(value) {
  return typeof value === 'string' && IDENTIFIER_RE.test(value);
}

export function isSurfaceId(value) {
  return typeof value === 'string' && SURFACE_ID_RE.test(value);
}

export function isMcpAppOrigin(value) {
  if (typeof value !== 'string') return false;
  let parsed;
  try {
    parsed = new URL(value);
  } catch {
    return false;
  }
  return (
    parsed.protocol === 'https:'
    && parsed.origin === value
    && parsed.port !== '0'
    && parsed.hostname.length <= 253
    && parsed.hostname
      .split('.')
      .every(label => /^[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?$/.test(label))
  );
}

export function isSurfaceOrigin(value) {
  if (typeof value !== 'string' || /\s/.test(value) || !LITERAL_ORIGIN_RE.test(value)) {
    return null;
  }
  let parsed;
  try {
    parsed = new URL(value);
  } catch {
    return null;
  }
  if (!['http:', 'https:'].includes(parsed.protocol)) return null;
  if (parsed.username || parsed.password || parsed.search || parsed.hash || parsed.pathname !== '/') {
    return null;
  }
  if (!parsed.hostname || parsed.origin === 'null' || parsed.port === '0') return null;
  const bare = value.endsWith('/') && !value.endsWith('//') ? value.slice(0, -1) : value;
  if (/[?#]/.test(bare) || bare.slice(parsed.protocol.length + 2).includes('/')) return null;
  const host = parsed.hostname;
  if (
    parsed.protocol === 'http:'
    && host !== 'localhost'
    && host !== '[::1]'
    && !/^127(?:\.\d+){3}$/.test(host)
  ) {
    return null;
  }
  return parsed.origin;
}

export function parseSurfacesCsv(raw) {
  if (typeof raw !== 'string' || !raw.trim()) {
    return { ok: false, surfaces: null };
  }
  const seen = new Set();
  const surfaces = [];
  for (const segment of raw.split(',')) {
    const trimmed = segment.trim();
    if (!trimmed || !isSurfaceId(trimmed)) {
      return { ok: false, surfaces: null };
    }
    if (!seen.has(trimmed)) {
      seen.add(trimmed);
      surfaces.push(trimmed);
    }
  }
  return surfaces.length > 0 ? { ok: true, surfaces } : { ok: false, surfaces: null };
}

export function isSupportedManagedServeClientVersion(version) {
  if (typeof version !== 'string') return false;
  const match = STABLE_SEMVER_RE.exec(version.trim());
  if (!match) return false;
  const major = Number(match[1]);
  const minor = Number(match[2]);
  return major === 2 && minor >= 6;
}

export function runtimeSupportsMcpAppPreview(mod) {
  return (
    typeof mod?.runTry === 'function'
    && mod.runTry.supportsMcpAppPreview === true
    && mod.runTry.supportsInteractiveMcpApp === true
  );
}

export function runtimeSupportsEmbedHostMode(mod) {
  return typeof mod?.runTry === 'function' && mod.runTry.supportsEmbedHostMode === true;
}

/**
 * Reads an exclusive camelCase/snake_case field pair without allowing null/invalid fallthrough
 * or conflicting dual definitions.
 */
function readStrictAlias(obj, primary, alias) {
  if (!isPlainObject(obj)) return { ok: true, present: false, value: undefined };
  const hasPrimary = Object.hasOwn(obj, primary);
  const hasAlias = alias !== undefined && Object.hasOwn(obj, alias);
  if (hasPrimary && hasAlias) {
    return { ok: false, present: true, value: undefined };
  }
  if (hasPrimary) {
    if (obj[primary] === undefined) return { ok: true, present: false, value: undefined };
    return { ok: true, present: true, value: obj[primary] };
  }
  if (hasAlias) {
    if (obj[alias] === undefined) return { ok: true, present: false, value: undefined };
    return { ok: true, present: true, value: obj[alias] };
  }
  return { ok: true, present: false, value: undefined };
}

function validateAudienceField(obj) {
  if (!isPlainObject(obj) || !Object.hasOwn(obj, 'audience') || obj.audience === undefined) {
    return { ok: true, present: false, value: undefined };
  }
  if (!isIdentifier(obj.audience)) {
    return { ok: false, present: true, value: undefined };
  }
  return { ok: true, present: true, value: obj.audience };
}

function validatePreviewActions(raw) {
  if (raw === undefined) return { ok: true, actions: undefined };
  if (!Array.isArray(raw) || raw.length > 32) return { ok: false, actions: null };
  const seen = new Set();
  const actions = [];
  for (const item of raw) {
    if (!isIdentifier(item) || seen.has(item)) return { ok: false, actions: null };
    seen.add(item);
    actions.push(item);
  }
  return { ok: true, actions };
}

function normalizeOriginList(raw) {
  if (!Array.isArray(raw) || raw.length === 0) return null;
  const origins = [];
  const seen = new Set();
  for (const item of raw) {
    const origin = isSurfaceOrigin(item);
    if (!origin) return null;
    if (!seen.has(origin)) {
      seen.add(origin);
      origins.push(origin);
    }
  }
  return origins.length > 0 ? origins : null;
}

function normalizeNavigationPaths(raw) {
  if (!Array.isArray(raw)) return null;
  const out = [];
  for (const item of raw) {
    if (
      typeof item !== 'string'
      || !NAV_PATH_RE.test(item)
      || item.split('/').some(seg => seg === '.' || seg === '..')
    ) {
      return null;
    }
    out.push(item.replace(/\/$/, ''));
  }
  return out;
}

function parseViewSurfaceId(view) {
  if (!isPlainObject(view)) return { ok: false, surfaceId: null };
  const field = readStrictAlias(view, 'surfaceId', 'surface_id');
  if (!field.ok || !field.present || !isSurfaceId(field.value)) {
    return { ok: false, surfaceId: null };
  }
  return { ok: true, surfaceId: field.value };
}

function parseViewHostModes(view) {
  const field = readStrictAlias(view, 'hostModes', 'host_modes');
  if (!field.ok) return { ok: false, present: true, modes: null };
  if (!field.present) return { ok: true, present: false, modes: null };
  if (!Array.isArray(field.value) || field.value.length === 0 || !field.value.every(isIdentifier)) {
    return { ok: false, present: true, modes: null };
  }
  return { ok: true, present: true, modes: field.value };
}

function modesSupportHostMode(modes, hostMode) {
  if (modes === null) return true;
  if (hostMode === 'mcp-app') {
    return modes.some(mode => mode === 'mcp-app' || mode === 'mcp_app');
  }
  return modes.includes(hostMode);
}

function parseViewFrameAncestors(view) {
  const field = readStrictAlias(view, 'frameAncestors', 'frame_ancestors');
  if (!field.ok) return { ok: false, present: true, origins: null };
  if (!field.present) return { ok: true, present: false, origins: null };
  const origins = normalizeOriginList(field.value);
  if (!origins) return { ok: false, present: true, origins: null };
  return { ok: true, present: true, origins };
}

function isViewAdmitted(view) {
  if (!isPlainObject(view)) return false;
  if (Object.hasOwn(view, 'admitted') && view.admitted !== true) return false;
  if (Object.hasOwn(view, 'enabled') && view.enabled !== true) return false;
  return true;
}

function failPlan(error_code, exit_code) {
  return { ok: false, delegate_plain_ui: true, error_code, exit_code };
}

function buildOptionalSurfaceProfile(mode, config, requiredFrameAncestors = null) {
  const profile = { mode };
  let hasOptional = false;
  if (requiredFrameAncestors) {
    profile.frameAncestors = requiredFrameAncestors;
    hasOptional = true;
  }
  const allowedField = readStrictAlias(config, 'allowedOrigins', 'allowed_origins');
  if (!allowedField.ok) return { ok: false, profile: null };
  if (allowedField.present) {
    const origins = normalizeOriginList(allowedField.value);
    if (!origins) return { ok: false, profile: null };
    profile.allowedOrigins = origins;
    hasOptional = true;
  }
  const navField = readStrictAlias(config, 'allowNavigationPaths', 'allow_navigation_paths');
  if (!navField.ok) return { ok: false, profile: null };
  if (navField.present) {
    const paths = normalizeNavigationPaths(navField.value);
    if (!paths) return { ok: false, profile: null };
    profile.allowNavigationPaths = paths;
    hasOptional = true;
  }
  const timeoutField = readStrictAlias(config, 'requestTimeoutMs', 'request_timeout_ms');
  if (!timeoutField.ok) return { ok: false, profile: null };
  if (timeoutField.present) {
    if (!Number.isInteger(timeoutField.value) || timeoutField.value < 1 || timeoutField.value > 120_000) {
      return { ok: false, profile: null };
    }
    profile.requestTimeoutMs = timeoutField.value;
    hasOptional = true;
  }
  return { ok: true, profile: hasOptional ? profile : undefined };
}

function validateMultiSurfaceViews(views, { requestedSurfaces, hostMode, hostAudience, requiredFrameAncestors }) {
  if (!Array.isArray(views)) {
    return { ok: false, error_code: 'missing_pin', exit_code: 2 };
  }
  const bySurface = new Map();
  for (const view of views) {
    const parsedId = parseViewSurfaceId(view);
    if (!parsedId.ok) {
      return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    }
    const list = bySurface.get(parsedId.surfaceId) ?? [];
    list.push(view);
    bySurface.set(parsedId.surfaceId, list);
  }

  const checkView = (sid, view) => {
    if (!isViewAdmitted(view)) {
      return { ok: false, error_code: 'surface_not_admitted', exit_code: 2 };
    }
    const aud = validateAudienceField(view);
    if (!aud.ok) return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    if (hostAudience !== undefined && aud.present && aud.value !== hostAudience) {
      return { ok: false, error_code: 'mismatched_audience', exit_code: 2 };
    }
    const modes = parseViewHostModes(view);
    if (!modes.ok) return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    if (hostMode && !modesSupportHostMode(modes.modes, hostMode)) {
      return { ok: false, error_code: 'unsupported_host_mode', exit_code: 2 };
    }
    const frames = parseViewFrameAncestors(view);
    if (!frames.ok) return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    if (requiredFrameAncestors && frames.present) {
      const allowedSet = new Set(frames.origins);
      if (!requiredFrameAncestors.every(origin => allowedSet.has(origin))) {
        return { ok: false, error_code: 'frame_origin_not_allowed', exit_code: 2 };
      }
    }
    if (!isIdentifier(view.endpoint)) {
      return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    }
    return {
      ok: true,
      record: {
        endpoint: view.endpoint,
        surface_id: sid,
        audience: aud.present ? aud.value : (hostAudience ?? null),
        host_mode: hostMode,
        enabled: true,
      },
      origins: frames.present ? frames.origins : null,
    };
  };

  if (requestedSurfaces && requestedSurfaces.length > 0) {
    const records = [];
    const originSets = [];
    for (const sid of requestedSurfaces) {
      const candidates = bySurface.get(sid) ?? [];
      if (candidates.length === 0) {
        return { ok: false, error_code: 'surface_not_admitted', exit_code: 2 };
      }
      if (candidates.length > 1) {
        return { ok: false, error_code: 'ambiguous_selection', exit_code: 2 };
      }
      const checked = checkView(sid, candidates[0]);
      if (!checked.ok) return checked;
      records.push(checked.record);
      originSets.push(checked.origins);
    }
    return { ok: true, admitted: records.map(r => r.surface_id), records, originSets };
  }

  const records = [];
  const originSets = [];
  const seen = new Set();
  for (const view of views) {
    const parsedId = parseViewSurfaceId(view);
    if (!parsedId.ok) return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    const sid = parsedId.surfaceId;
    if (!isViewAdmitted(view)) continue;
    const aud = validateAudienceField(view);
    if (!aud.ok) return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    if (hostAudience !== undefined && aud.present && aud.value !== hostAudience) continue;
    const modes = parseViewHostModes(view);
    if (!modes.ok) return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    if (hostMode && !modesSupportHostMode(modes.modes, hostMode)) continue;
    const frames = parseViewFrameAncestors(view);
    if (!frames.ok) return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    if (requiredFrameAncestors && frames.present) {
      const allowedSet = new Set(frames.origins);
      if (!requiredFrameAncestors.every(origin => allowedSet.has(origin))) continue;
    }
    if (!isIdentifier(view.endpoint)) {
      return { ok: false, error_code: 'missing_pin', exit_code: 2 };
    }
    if (seen.has(sid)) {
      return { ok: false, error_code: 'ambiguous_selection', exit_code: 2 };
    }
    seen.add(sid);
    records.push({
      endpoint: view.endpoint,
      surface_id: sid,
      audience: aud.present ? aud.value : (hostAudience ?? null),
      host_mode: hostMode,
      enabled: true,
    });
    originSets.push(frames.present ? frames.origins : null);
  }
  if (records.length === 0) {
    return { ok: false, error_code: 'surface_not_admitted', exit_code: 2 };
  }
  return { ok: true, admitted: records.map(r => r.surface_id), records, originSets };
}

function sameActions(a, b) {
  if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
  return a.every((item, idx) => item === b[idx]);
}

export function planManagedServe(input = {}) {
  const {
    serve,
    host_mode: rawHostMode,
    surfaces_csv: rawSurfacesCsv,
    client_version: clientVersion,
    supports_mcp_app_preview: supportsMcpAppPreview,
    supports_interactive_mcp_app: supportsInteractiveMcpApp,
    supports_embed_host_mode: supportsEmbedHostMode,
    trust_proxy: trustProxy,
    allow_origins: allowOrigins,
    serve_token: serveToken,
    incompatible_flag: incompatibleFlag,
    trusted_host_config: trustedHostConfig,
  } = input;

  const hasHostMode = rawHostMode !== undefined && rawHostMode !== null;
  const hasSurfaces = rawSurfacesCsv !== undefined && rawSurfacesCsv !== null;

  if (hasHostMode && (typeof rawHostMode !== 'string' || !VALID_HOST_MODES.includes(rawHostMode))) {
    return failPlan('invalid_host_mode', 2);
  }
  let surfaces;
  if (hasSurfaces) {
    const parsed = parseSurfacesCsv(rawSurfacesCsv);
    if (!parsed.ok) return failPlan('invalid_surfaces', 2);
    surfaces = parsed.surfaces;
  }

  if (!hasHostMode && !hasSurfaces) {
    return { ok: true, delegate_plain_ui: false, exit_code: 0 };
  }
  if (serve !== true) {
    return failPlan('serve_required', 2);
  }
  if (typeof incompatibleFlag === 'string' && incompatibleFlag.trim()) {
    return failPlan('incompatible_flags', 2);
  }
  if (!isSupportedManagedServeClientVersion(clientVersion)) {
    return failPlan('unsupported_runtime_client_version', 5);
  }

  const hostMode = hasHostMode ? rawHostMode : undefined;

  if (hostMode === 'mcp-app') {
    if (supportsMcpAppPreview !== true || supportsInteractiveMcpApp !== true) {
      return failPlan('missing_mcp_app_capability', 5);
    }
    if (
      trustProxy === true
      || allowOrigins === true
      || serveToken === true
      || (isPlainObject(trustedHostConfig)
        && Object.hasOwn(trustedHostConfig, 'surfaceProfile')
        && trustedHostConfig.surfaceProfile !== undefined)
    ) {
      return failPlan('isolated_listener_required', 2);
    }
    if (surfaces && surfaces.length > 1) {
      return failPlan('ambiguous_selection', 2);
    }
    if (!isPlainObject(trustedHostConfig)) {
      return failPlan('missing_pin', 2);
    }

    const hostAud = validateAudienceField(trustedHostConfig);
    if (!hostAud.ok) return failPlan('missing_pin', 2);
    const hostAudience = hostAud.present ? hostAud.value : undefined;

    const hasNestedMcpApp = Object.hasOwn(trustedHostConfig, 'mcpApp') && trustedHostConfig.mcpApp !== undefined;
    if (hasNestedMcpApp && !isPlainObject(trustedHostConfig.mcpApp)) {
      return failPlan('missing_pin', 2);
    }
    const pinBase = hasNestedMcpApp ? trustedHostConfig.mcpApp : trustedHostConfig;
    const pinAud = validateAudienceField(pinBase);
    if (!pinAud.ok) return failPlan('missing_pin', 2);
    if (hostAudience !== undefined && pinAud.present && pinAud.value !== hostAudience) {
      return failPlan('mismatched_audience', 2);
    }

    const pinSurfaceField = readStrictAlias(pinBase, 'surfaceId', 'surface_id');
    if (!pinSurfaceField.ok) return failPlan('missing_pin', 2);
    if (pinSurfaceField.present && !isSurfaceId(pinSurfaceField.value)) {
      return failPlan('missing_pin', 2);
    }
    let pinSurfaceId = pinSurfaceField.present ? pinSurfaceField.value : undefined;
    if (hasNestedMcpApp) {
      const topSurfaceField = readStrictAlias(trustedHostConfig, 'surfaceId', 'surface_id');
      if (!topSurfaceField.ok) return failPlan('missing_pin', 2);
      if (topSurfaceField.present && !isSurfaceId(topSurfaceField.value)) {
        return failPlan('missing_pin', 2);
      }
      if (topSurfaceField.present) {
        if (pinSurfaceId && topSurfaceField.value !== pinSurfaceId) {
          return failPlan('ambiguous_selection', 2);
        }
        pinSurfaceId = topSurfaceField.value;
      }
    }

    const hasViews = Object.hasOwn(trustedHostConfig, 'views') && trustedHostConfig.views !== undefined;
    if (!pinSurfaceId && !hasViews) {
      // CLI --surfaces may only narrow an already-trusted pin or view list; never invent one.
      return failPlan('missing_pin', 2);
    }

    if (surfaces && surfaces.length === 1 && pinSurfaceId && surfaces[0] !== pinSurfaceId) {
      return failPlan('ambiguous_selection', 2);
    }
    const requestedSurfaceId = surfaces?.[0] ?? pinSurfaceId;

    let selectedView = null;
    if (hasViews) {
      if (!Array.isArray(trustedHostConfig.views)) {
        return failPlan('missing_pin', 2);
      }
      const allViews = trustedHostConfig.views;
      for (const view of allViews) {
        if (!parseViewSurfaceId(view).ok) return failPlan('missing_pin', 2);
      }
      if (requestedSurfaceId) {
        const matches = allViews.filter(v => parseViewSurfaceId(v).surfaceId === requestedSurfaceId);
        if (matches.length === 0) return failPlan('surface_not_admitted', 2);
        if (matches.length > 1) return failPlan('ambiguous_selection', 2);
        const view = matches[0];
        if (!isViewAdmitted(view)) return failPlan('surface_not_admitted', 2);
        const viewAud = validateAudienceField(view);
        if (!viewAud.ok) return failPlan('missing_pin', 2);
        if (hostAudience !== undefined && viewAud.present && viewAud.value !== hostAudience) {
          return failPlan('mismatched_audience', 2);
        }
        const viewModes = parseViewHostModes(view);
        if (!viewModes.ok) return failPlan('missing_pin', 2);
        if (!modesSupportHostMode(viewModes.modes, 'mcp-app')) {
          return failPlan('unsupported_host_mode', 2);
        }
        selectedView = view;
      } else {
        const admittedCandidates = [];
        for (const view of allViews) {
          if (!isViewAdmitted(view)) continue;
          const viewAud = validateAudienceField(view);
          if (!viewAud.ok) return failPlan('missing_pin', 2);
          const viewModes = parseViewHostModes(view);
          if (!viewModes.ok) return failPlan('missing_pin', 2);
          if (!modesSupportHostMode(viewModes.modes, 'mcp-app')) continue;
          if (hostAudience !== undefined && viewAud.present && viewAud.value !== hostAudience) {
            return failPlan('mismatched_audience', 2);
          }
          admittedCandidates.push(view);
        }
        if (admittedCandidates.length === 0) return failPlan('surface_not_admitted', 2);
        if (admittedCandidates.length > 1) return failPlan('ambiguous_selection', 2);
        selectedView = admittedCandidates[0];
      }
    }

    const pinHostOriginField = readStrictAlias(pinBase, 'hostOrigin', 'origin');
    const topHostOriginField = readStrictAlias(trustedHostConfig, 'hostOrigin', 'origin');
    const viewHostOriginField = selectedView ? readStrictAlias(selectedView, 'hostOrigin', 'origin') : { ok: true, present: false };
    if (!pinHostOriginField.ok || !topHostOriginField.ok || !viewHostOriginField.ok) {
      return failPlan('missing_pin', 2);
    }

    const pinOriginVal = pinHostOriginField.present ? pinHostOriginField.value : (topHostOriginField.present ? topHostOriginField.value : undefined);
    const pinEndpointVal = pinBase.endpoint ?? trustedHostConfig.endpoint;
    const pinPrincipalVal = pinBase.principal_session_id ?? trustedHostConfig.principal_session_id;
    const pinActionsVal = Object.hasOwn(pinBase, 'actions') && pinBase.actions !== undefined
      ? pinBase.actions
      : (Object.hasOwn(trustedHostConfig, 'actions') ? trustedHostConfig.actions : undefined);

    if (selectedView) {
      const viewAud = validateAudienceField(selectedView);
      if (!viewAud.ok) return failPlan('missing_pin', 2);
      if (pinAud.present && viewAud.present && pinAud.value !== viewAud.value) {
        return failPlan('mismatched_audience', 2);
      }
      if (pinEndpointVal !== undefined && selectedView.endpoint !== undefined && pinEndpointVal !== selectedView.endpoint) {
        return failPlan('ambiguous_selection', 2);
      }
      if (pinOriginVal !== undefined && viewHostOriginField.present && pinOriginVal !== viewHostOriginField.value) {
        return failPlan('ambiguous_selection', 2);
      }
      if (
        pinPrincipalVal !== undefined
        && selectedView.principal_session_id !== undefined
        && pinPrincipalVal !== selectedView.principal_session_id
      ) {
        return failPlan('ambiguous_selection', 2);
      }
      if (pinActionsVal !== undefined && selectedView.actions !== undefined && !sameActions(pinActionsVal, selectedView.actions)) {
        return failPlan('ambiguous_selection', 2);
      }
    }

    const hostOrigin = (viewHostOriginField.present ? viewHostOriginField.value : undefined) ?? pinOriginVal;
    const endpoint = selectedView?.endpoint ?? pinEndpointVal;
    const surfaceId = (selectedView ? parseViewSurfaceId(selectedView).surfaceId : undefined) ?? pinSurfaceId;
    const audience = selectedView?.audience ?? (pinAud.present ? pinAud.value : undefined) ?? hostAudience;
    const principalSessionId = selectedView?.principal_session_id ?? pinPrincipalVal;
    const rawActions = selectedView?.actions !== undefined ? selectedView.actions : pinActionsVal;

    if (hostAudience !== undefined && audience !== undefined && hostAudience !== audience) {
      return failPlan('mismatched_audience', 2);
    }
    if (
      !isMcpAppOrigin(hostOrigin)
      || !isIdentifier(endpoint)
      || !isSurfaceId(surfaceId)
      || !isIdentifier(audience)
      || !isIdentifier(principalSessionId)
    ) {
      return failPlan('missing_pin', 2);
    }
    const actionsCheck = validatePreviewActions(rawActions);
    if (!actionsCheck.ok) return failPlan('missing_pin', 2);

    if (selectedView) {
      const viewFrames = parseViewFrameAncestors(selectedView);
      if (!viewFrames.ok) return failPlan('missing_pin', 2);
      if (viewFrames.present && !viewFrames.origins.includes(hostOrigin)) {
        return failPlan('frame_origin_not_allowed', 2);
      }
    }

    const mcpAppPins = {
      hostOrigin,
      endpoint,
      surfaceId,
      audience,
      principal_session_id: principalSessionId,
      ...(actionsCheck.actions !== undefined ? { actions: actionsCheck.actions } : {}),
    };

    return {
      ok: true,
      delegate_plain_ui: true,
      host_mode: 'mcp-app',
      surfaces: [surfaceId],
      mcp_app_pins: mcpAppPins,
      admitted_surfaces: [surfaceId],
      admitted_records: [
        {
          endpoint,
          surface_id: surfaceId,
          audience,
          host_mode: 'mcp-app',
          enabled: true,
        },
      ],
      exit_code: 0,
    };
  }

  if (hostMode === 'embed') {
    if (supportsEmbedHostMode !== true) {
      return failPlan('missing_embed_capability', 5);
    }
    if (!isPlainObject(trustedHostConfig)) {
      return failPlan('missing_pin', 2);
    }
    const hostAud = validateAudienceField(trustedHostConfig);
    if (!hostAud.ok) return failPlan('missing_pin', 2);
    const hostAudience = hostAud.present ? hostAud.value : undefined;

    if (surfaces && surfaces.length > 0 && !Array.isArray(trustedHostConfig.views)) {
      return failPlan('missing_pin', 2);
    }

    const hostFramesField = readStrictAlias(trustedHostConfig, 'frameAncestors', 'frame_ancestors');
    if (!hostFramesField.ok) return failPlan('missing_pin', 2);
    let frameAncestors = null;
    if (hostFramesField.present) {
      frameAncestors = normalizeOriginList(hostFramesField.value);
      if (!frameAncestors) return failPlan('missing_pin', 2);
    } else if (isPlainObject(trustedHostConfig.surfaceProfile) && Object.hasOwn(trustedHostConfig.surfaceProfile, 'frameAncestors')) {
      frameAncestors = normalizeOriginList(trustedHostConfig.surfaceProfile.frameAncestors);
      if (!frameAncestors) return failPlan('missing_pin', 2);
    }

    let admittedSurfaces = surfaces ? [...surfaces] : [];
    let admittedRecords = [];
    if (Object.hasOwn(trustedHostConfig, 'views') && trustedHostConfig.views !== undefined) {
      const viewResult = validateMultiSurfaceViews(trustedHostConfig.views, {
        requestedSurfaces: surfaces,
        hostMode: 'embed',
        hostAudience,
        requiredFrameAncestors: frameAncestors,
      });
      if (!viewResult.ok) return failPlan(viewResult.error_code, viewResult.exit_code);
      admittedSurfaces = viewResult.admitted;
      admittedRecords = viewResult.records;
      if (!frameAncestors) {
        let intersection = null;
        for (const origins of viewResult.originSets) {
          if (!origins || origins.length === 0) {
            intersection = [];
            break;
          }
          if (intersection === null) {
            intersection = origins;
          } else {
            const set = new Set(origins);
            intersection = intersection.filter(origin => set.has(origin));
          }
        }
        frameAncestors = intersection && intersection.length > 0 ? intersection : null;
      }
    }

    if (!frameAncestors || frameAncestors.length === 0) {
      return failPlan('missing_pin', 2);
    }

    const profileSource = isPlainObject(trustedHostConfig.surfaceProfile)
      ? { ...trustedHostConfig, ...trustedHostConfig.surfaceProfile }
      : trustedHostConfig;
    const built = buildOptionalSurfaceProfile('embed', profileSource, frameAncestors);
    if (!built.ok) return failPlan('missing_pin', 2);

    return {
      ok: true,
      delegate_plain_ui: true,
      host_mode: 'embed',
      ...(admittedSurfaces.length > 0 ? { surfaces: admittedSurfaces } : {}),
      surface_profile: built.profile,
      admitted_surfaces: admittedSurfaces,
      admitted_records: admittedRecords,
      exit_code: 0,
    };
  }

  // hostMode === 'web' or surfaces-only without --host-mode (effective host mode: 'web')
  const effectiveHostMode = 'web';
  if (surfaces && surfaces.length > 0) {
    if (!isPlainObject(trustedHostConfig) || !Array.isArray(trustedHostConfig.views)) {
      return failPlan('missing_pin', 2);
    }
  }
  let admittedSurfaces = surfaces ? [...surfaces] : [];
  let admittedRecords = [];
  let surfaceProfile;
  if (isPlainObject(trustedHostConfig)) {
    const hostAud = validateAudienceField(trustedHostConfig);
    if (!hostAud.ok) return failPlan('missing_pin', 2);
    const hostAudience = hostAud.present ? hostAud.value : undefined;
    if (Object.hasOwn(trustedHostConfig, 'views') && trustedHostConfig.views !== undefined) {
      const viewResult = validateMultiSurfaceViews(trustedHostConfig.views, {
        requestedSurfaces: surfaces,
        hostMode: effectiveHostMode,
        hostAudience,
        requiredFrameAncestors: null,
      });
      if (!viewResult.ok) return failPlan(viewResult.error_code, viewResult.exit_code);
      admittedSurfaces = viewResult.admitted;
      admittedRecords = viewResult.records;
    }
    const profileSource = isPlainObject(trustedHostConfig.surfaceProfile)
      ? { ...trustedHostConfig, ...trustedHostConfig.surfaceProfile }
      : trustedHostConfig;
    const built = buildOptionalSurfaceProfile('web_standalone', profileSource, null);
    if (!built.ok) return failPlan('missing_pin', 2);
    surfaceProfile = built.profile;
  }

  return {
    ok: true,
    delegate_plain_ui: true,
    ...(hostMode ? { host_mode: hostMode } : {}),
    ...(admittedSurfaces.length > 0 ? { surfaces: admittedSurfaces } : {}),
    ...(surfaceProfile ? { surface_profile: surfaceProfile } : {}),
    admitted_surfaces: admittedSurfaces,
    admitted_records: admittedRecords,
    exit_code: 0,
  };
}

function readTrustedConfigFileSafe(absPath) {
  if (!isAbsolute(absPath)) {
    return {
      ok: false,
      exitCode: 2,
      errorCode: 'missing_pin',
      message: `${TRUSTED_HOST_CONFIG_FILE_ENV} must be an absolute path.`,
    };
  }
  // Verify every ancestor directory from filesystem root is a real non-symlink directory.
  const root = parsePath(absPath).root;
  const relParts = absPath.slice(root.length).split(sep).filter(Boolean);
  let cursor = root;
  for (let i = 0; i < relParts.length - 1; i += 1) {
    cursor = join(cursor, relParts[i]);
    let st;
    try {
      st = lstatSync(cursor);
    } catch {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_FILE_ENV} could not be read.`,
      };
    }
    if (st.isSymbolicLink() || !st.isDirectory()) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_FILE_ENV} must not traverse a symlinked parent directory.`,
      };
    }
  }
  let targetLstat;
  try {
    targetLstat = lstatSync(absPath);
  } catch {
    return {
      ok: false,
      exitCode: 2,
      errorCode: 'missing_pin',
      message: `${TRUSTED_HOST_CONFIG_FILE_ENV} could not be read.`,
    };
  }
  if (targetLstat.isSymbolicLink() || !targetLstat.isFile()) {
    return {
      ok: false,
      exitCode: 2,
      errorCode: 'missing_pin',
      message: `${TRUSTED_HOST_CONFIG_FILE_ENV} must point to a regular non-symlink file.`,
    };
  }
  const noFollow = fsConstants.O_NOFOLLOW ?? 0;
  const nonBlock = fsConstants.O_NONBLOCK ?? 0;
  let fd;
  try {
    fd = openSync(absPath, fsConstants.O_RDONLY | noFollow | nonBlock);
  } catch {
    return {
      ok: false,
      exitCode: 2,
      errorCode: 'missing_pin',
      message: `${TRUSTED_HOST_CONFIG_FILE_ENV} could not be opened as a regular non-symlink file.`,
    };
  }
  try {
    const stat = fstatSync(fd);
    if (!stat.isFile() || stat.dev !== targetLstat.dev || stat.ino !== targetLstat.ino) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_FILE_ENV} must point to a regular non-symlink file.`,
      };
    }
    if (stat.size > MAX_TRUSTED_HOST_CONFIG_BYTES) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_FILE_ENV} exceeds the 1 MiB size limit.`,
      };
    }
    const chunks = [];
    let total = 0;
    const buf = Buffer.allocUnsafe(64 * 1024);
    for (;;) {
      const n = readSync(fd, buf, 0, buf.length, null);
      if (n <= 0) break;
      total += n;
      if (total > MAX_TRUSTED_HOST_CONFIG_BYTES) {
        return {
          ok: false,
          exitCode: 2,
          errorCode: 'missing_pin',
          message: `${TRUSTED_HOST_CONFIG_FILE_ENV} exceeds the 1 MiB size limit.`,
        };
      }
      chunks.push(Buffer.from(buf.subarray(0, n)));
    }
    const text = Buffer.concat(chunks, total).toString('utf8');
    let parsed;
    try {
      parsed = JSON.parse(text);
    } catch {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `Invalid JSON in ${TRUSTED_HOST_CONFIG_FILE_ENV}.`,
      };
    }
    if (!isPlainObject(parsed)) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_FILE_ENV} must contain a JSON object.`,
      };
    }
    return { ok: true, config: parsed };
  } finally {
    closeSync(fd);
  }
}

export function loadTrustedHostConfig({ env = process.env, ports = {} } = {}) {
  const hasInlineKey = Boolean(env && Object.hasOwn(env, TRUSTED_HOST_CONFIG_ENV) && env[TRUSTED_HOST_CONFIG_ENV] !== undefined);
  const hasFileKey = Boolean(env && Object.hasOwn(env, TRUSTED_HOST_CONFIG_FILE_ENV) && env[TRUSTED_HOST_CONFIG_FILE_ENV] !== undefined);

  if (hasInlineKey && hasFileKey) {
    return {
      ok: false,
      exitCode: 2,
      errorCode: 'ambiguous_selection',
      message: `Set only one of ${TRUSTED_HOST_CONFIG_ENV} or ${TRUSTED_HOST_CONFIG_FILE_ENV}, not both.`,
    };
  }

  if (ports?.trustedHostConfig !== undefined) {
    if (!isPlainObject(ports.trustedHostConfig)) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: 'Trusted host config must be a plain JSON object.',
      };
    }
    return { ok: true, config: ports.trustedHostConfig };
  }

  if (ports?.mcpApp !== undefined) {
    if (!isPlainObject(ports.mcpApp)) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: 'Trusted host mcpApp pin must be a plain JSON object.',
      };
    }
    return { ok: true, config: { mcpApp: ports.mcpApp } };
  }

  if (hasInlineKey) {
    const raw = env[TRUSTED_HOST_CONFIG_ENV];
    if (typeof raw !== 'string' || !raw.trim()) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_ENV} must not be blank.`,
      };
    }
    if (Buffer.byteLength(raw, 'utf8') > MAX_TRUSTED_HOST_CONFIG_BYTES) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_ENV} exceeds the 1 MiB size limit.`,
      };
    }
    let parsed;
    try {
      parsed = JSON.parse(raw);
    } catch {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `Invalid JSON in ${TRUSTED_HOST_CONFIG_ENV}.`,
      };
    }
    if (!isPlainObject(parsed)) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_ENV} must parse to a JSON object.`,
      };
    }
    return { ok: true, config: parsed };
  }

  if (hasFileKey) {
    const raw = env[TRUSTED_HOST_CONFIG_FILE_ENV];
    if (typeof raw !== 'string' || !raw.trim()) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_FILE_ENV} must not be blank.`,
      };
    }
    return readTrustedConfigFileSafe(raw.trim());
  }

  return { ok: true, config: undefined };
}

function diagnosticForPlanFailure(errorCode, { hostMode, clientVersion }) {
  const ver = typeof clientVersion === 'string' && clientVersion.trim() ? ` (${clientVersion.trim()})` : '';
  switch (errorCode) {
    case 'invalid_host_mode':
      return 'Invalid --host-mode value. Expected: mcp-app, web, embed. Run pdd . --help.';
    case 'invalid_surfaces':
      return 'Invalid --surfaces value. Expected a non-empty comma-separated list of valid surface identifiers with no empty items. Run pdd . --help.';
    case 'serve_required':
      return '--host-mode and --surfaces require --serve.';
    case 'incompatible_flags':
      return '--host-mode and --surfaces cannot be combined with non-serve direct execution options.';
    case 'unsupported_runtime_client_version':
      return `The loaded @promptdriven/runtime-client${ver} does not support managed preview serve (requires >= 2.6.0). Run \`pdd update\` or update @promptdriven/runtime-client.`;
    case 'missing_mcp_app_capability':
      return `The loaded @promptdriven/runtime-client${ver} does not advertise MCP App preview capabilities (missing runTry.supportsMcpAppPreview === true and runTry.supportsInteractiveMcpApp === true). Run \`pdd update\` or update @promptdriven/runtime-client.`;
    case 'missing_embed_capability':
      return `The loaded @promptdriven/runtime-client${ver} does not advertise embed host-mode capabilities (missing runTry.supportsEmbedHostMode === true). Run \`pdd update\` or update @promptdriven/runtime-client.`;
    case 'isolated_listener_required':
      return '--host-mode mcp-app requires an isolated listener (omit --trust-proxy, --allow-origins, --serve-token, --serve-header, and surfaceProfile).';
    case 'missing_pin':
      if (hostMode === 'embed') {
        return '--host-mode embed requires trusted host frameAncestors origins (and views when --surfaces is set) via PDD_TRUSTED_HOST_CONFIG or PDD_TRUSTED_HOST_CONFIG_FILE.';
      }
      if (hostMode === 'mcp-app') {
        return '--host-mode mcp-app requires valid trusted host pins (hostOrigin, endpoint, surfaceId/views, audience, principal_session_id via PDD_TRUSTED_HOST_CONFIG or PDD_TRUSTED_HOST_CONFIG_FILE).';
      }
      return '--surfaces requires a trusted host config with admitted views (set PDD_TRUSTED_HOST_CONFIG or PDD_TRUSTED_HOST_CONFIG_FILE) so unselected surfaces are never exposed.';
    case 'mismatched_audience':
      return 'Refused managed serve startup: requested surface or pin audience does not match the trusted host audience.';
    case 'surface_not_admitted':
      return 'Refused managed serve startup: requested surface is excluded or not admitted by the trusted host configuration.';
    case 'unsupported_host_mode':
      return `Refused managed serve startup: requested surface does not allow --host-mode ${hostMode ?? 'web'}.`;
    case 'frame_origin_not_allowed':
      return 'Refused managed serve startup: trusted host frame origin is not permitted by the admitted surface frameAncestors.';
    case 'ambiguous_selection':
      return 'Refused managed serve startup: ambiguous surface selection or conflicting pin and view configuration.';
    default:
      return `Refused managed serve startup (${errorCode}).`;
  }
}

async function readBoundedResponseText(response, maxBytes = MAX_INTERCEPTED_BODY_BYTES) {
  const lenHdr = response?.headers?.get?.('content-length');
  if (typeof lenHdr === 'string' && /^\d+$/.test(lenHdr.trim()) && Number(lenHdr.trim()) > maxBytes) {
    return { ok: false, text: null };
  }
  if (!response.body || typeof response.body.getReader !== 'function') {
    const text = await response.text();
    if (Buffer.byteLength(text, 'utf8') > maxBytes) return { ok: false, text: null };
    return { ok: true, text };
  }
  const reader = response.body.getReader();
  const chunks = [];
  let total = 0;
  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) break;
      const chunk = value instanceof Uint8Array ? value : Buffer.from(value);
      total += chunk.byteLength;
      if (total > maxBytes) {
        try { await reader.cancel(); } catch { /* ignore */ }
        return { ok: false, text: null };
      }
      chunks.push(chunk);
    }
    return { ok: true, text: Buffer.concat(chunks, total).toString('utf8') };
  } catch {
    return { ok: false, text: null };
  }
}

function jsonErrorResponse(status, code = 'surface-unavailable') {
  return new Response(JSON.stringify({ error: { code } }), {
    status,
    headers: { 'content-type': 'application/json; charset=utf-8' },
  });
}

function stripExcludedScreensRecursive(value, admittedSurfaceSet, seen = new WeakSet()) {
  if (Array.isArray(value)) {
    if (seen.has(value)) return value;
    seen.add(value);
    return value.map(item => stripExcludedScreensRecursive(item, admittedSurfaceSet, seen));
  }
  if (!isPlainObject(value)) return value;
  if (seen.has(value)) return value;
  seen.add(value);
  const out = {};
  for (const [key, val] of Object.entries(value)) {
    if (key === 'screens' && Array.isArray(val)) {
      out[key] = val.filter(item => typeof item === 'string' && admittedSurfaceSet.has(item));
    } else {
      out[key] = stripExcludedScreensRecursive(val, admittedSurfaceSet, seen);
    }
  }
  return out;
}

function parseInitJsonBody(body) {
  if (typeof body === 'string') {
    if (Buffer.byteLength(body, 'utf8') > MAX_INTERCEPTED_BODY_BYTES) return null;
    try { return JSON.parse(body); } catch { return null; }
  }
  if (body instanceof Uint8Array || Buffer.isBuffer(body)) {
    if (body.byteLength > MAX_INTERCEPTED_BODY_BYTES) return null;
    try { return JSON.parse(Buffer.from(body).toString('utf8')); } catch { return null; }
  }
  return null;
}

function normalizeAdmissionRecords(input) {
  if (!Array.isArray(input) || input.length === 0) return [];
  const records = [];
  for (const item of input) {
    if (isPlainObject(item) && isIdentifier(item.endpoint) && isSurfaceId(item.surface_id)) {
      records.push({
        endpoint: item.endpoint,
        surface_id: item.surface_id,
        audience: item.audience ?? null,
        host_mode: item.host_mode ?? 'web',
        enabled: item.enabled !== false,
      });
    }
  }
  return records;
}

export function withAdmittedSurfaceFilter(baseFetch, admittedRecordsInput) {
  const records = normalizeAdmissionRecords(admittedRecordsInput);
  if (typeof baseFetch !== 'function' || records.length === 0) {
    return baseFetch;
  }

  const admittedSurfaceSet = new Set(records.map(r => r.surface_id));
  const admittedEndpoints = new Set(records.map(r => r.endpoint));
  const byEndpointSurface = new Map(records.map(r => [`${r.endpoint}\0${r.surface_id}`, r]));

  return async function filteredSurfaceFetch(url, init) {
    let parsedUrl = null;
    let pathname = '';
    try {
      parsedUrl = new URL(typeof url === 'string' ? url : String(url), 'http://127.0.0.1');
      pathname = parsedUrl.pathname;
    } catch {
      pathname = String(url ?? '');
    }
    const query = parsedUrl?.searchParams ?? new URLSearchParams();
    const method = String(init?.method ?? 'GET').toUpperCase();

    // 1. Intercept /v1/try/<id>/model so try-http.mjs cannot expose unrelated HTTP routes or Screen.
    if (method === 'GET' && /\/v1\/try\/[^/]+\/model\/?$/.test(pathname)) {
      const response = await baseFetch(url, init);
      if (!response || response.status !== 200) return response;
      const read = await readBoundedResponseText(response);
      if (!read.ok) return jsonErrorResponse(502);
      let doc;
      try { doc = JSON.parse(read.text); } catch { return jsonErrorResponse(502); }
      if (!isPlainObject(doc)) return jsonErrorResponse(502);
      const rewritten = {
        ...doc,
        app_map: false,
        ...(Array.isArray(doc.entries)
          ? {
            entries: doc.entries.map(entry => {
              if (!isPlainObject(entry)) return entry;
              const { http: _dropHttp, ...rest } = entry;
              return rest;
            }),
          }
          : {}),
      };
      const headers = new Headers(response.headers);
      headers.delete('content-length');
      headers.set('content-type', 'application/json; charset=utf-8');
      return new Response(JSON.stringify(rewritten), {
        status: response.status,
        statusText: response.statusText,
        headers,
      });
    }

    // 2. Intercept /api/surfaces/revoke: refuse principal-wide revocation under narrowed --surfaces.
    if (/\/api\/surfaces\/revoke\/?$/.test(pathname)) {
      return jsonErrorResponse(403);
    }

    // 3. Intercept /api/surfaces/worlds/mutate: enforce admitted endpoint, widgets:<admitted>, widget:<admitted>/*.
    if (/\/api\/surfaces\/worlds\/mutate\/?$/.test(pathname)) {
      const endpoint = query.get('endpoint');
      if (!endpoint || !admittedEndpoints.has(endpoint)) {
        return jsonErrorResponse(404);
      }
      const body = parseInitJsonBody(init?.body);
      if (!isPlainObject(body)) return jsonErrorResponse(403);
      const pk = body.partition_key;
      if (typeof pk !== 'string' || !pk.startsWith('widgets:')) {
        return jsonErrorResponse(403);
      }
      const targetSurface = pk.slice('widgets:'.length);
      if (!byEndpointSurface.has(`${endpoint}\0${targetSurface}`)) {
        return jsonErrorResponse(403);
      }
      if (!isPlainObject(body.updates)) return jsonErrorResponse(403);
      const expectedPrefix = `widget:${targetSurface}/`;
      const updateKeys = Object.keys(body.updates);
      if (updateKeys.length === 0 || !updateKeys.every(k => k.startsWith(expectedPrefix))) {
        return jsonErrorResponse(403);
      }
      return baseFetch(url, init);
    }

    // 4. Intercept /api/surfaces/world and /api/surfaces/events: enforce admitted endpoint & partition.
    if (/\/api\/surfaces\/world\/?$/.test(pathname)) {
      const endpoint = query.get('endpoint');
      if (!endpoint || !admittedEndpoints.has(endpoint)) {
        return jsonErrorResponse(404);
      }
      const pk = query.get('partition_key');
      if (typeof pk === 'string' && pk.startsWith('widgets:')) {
        const targetSurface = pk.slice('widgets:'.length);
        if (!byEndpointSurface.has(`${endpoint}\0${targetSurface}`)) {
          return jsonErrorResponse(403);
        }
      }
      return baseFetch(url, init);
    }
    if (/\/api\/surfaces\/events\/?$/.test(pathname)) {
      const endpoint = query.get('endpoint');
      if (!endpoint || !admittedEndpoints.has(endpoint)) {
        return jsonErrorResponse(404);
      }
      return baseFetch(url, init);
    }

    // 5. Intercept /api/surfaces/views/<surface> and /api/surfaces/slots/<surface>/*
    const viewOrSlotMatch = /\/api\/surfaces\/(views|slots)\/([^/?#]+)/.exec(pathname);
    if (viewOrSlotMatch) {
      const kind = viewOrSlotMatch[1];
      let requestedSurface;
      try { requestedSurface = decodeURIComponent(viewOrSlotMatch[2]); } catch { requestedSurface = viewOrSlotMatch[2]; }
      const endpoint = query.get('endpoint');
      const rec = endpoint ? byEndpointSurface.get(`${endpoint}\0${requestedSurface}`) : null;
      if (!rec) {
        return jsonErrorResponse(404);
      }
      const response = await baseFetch(url, init);
      if (kind !== 'views' || !response || response.status !== 200) {
        return response;
      }
      const read = await readBoundedResponseText(response);
      if (!read.ok) return jsonErrorResponse(502);
      let viewDoc;
      try { viewDoc = JSON.parse(read.text); } catch { return jsonErrorResponse(502); }
      if (!isPlainObject(viewDoc)) return jsonErrorResponse(502);
      if (Object.hasOwn(viewDoc, 'surface_id') && viewDoc.surface_id !== rec.surface_id) {
        return jsonErrorResponse(502);
      }
      if (Object.hasOwn(viewDoc, 'endpoint') && viewDoc.endpoint !== rec.endpoint) {
        return jsonErrorResponse(502);
      }
      if (rec.audience !== null && Object.hasOwn(viewDoc, 'audience') && viewDoc.audience !== rec.audience) {
        return jsonErrorResponse(502);
      }
      const projected = isPlainObject(viewDoc.view_ir)
        ? { ...viewDoc, view_ir: stripExcludedScreensRecursive(viewDoc.view_ir, admittedSurfaceSet) }
        : viewDoc;
      const headers = new Headers(response.headers);
      headers.delete('content-length');
      headers.set('content-type', 'application/json; charset=utf-8');
      return new Response(JSON.stringify(projected), {
        status: response.status,
        statusText: response.statusText,
        headers,
      });
    }

    // 6. Intercept /api/surfaces/discovery: fail-closed on non-2xx, empty, partial, duplicate, or mismatched records.
    if (/\/api\/surfaces\/discovery\/?$/.test(pathname)) {
      const response = await baseFetch(url, init);
      if (!response || response.status !== 200) {
        return jsonErrorResponse(502);
      }
      const read = await readBoundedResponseText(response);
      if (!read.ok) return jsonErrorResponse(502);
      let doc;
      try { doc = JSON.parse(read.text); } catch { return jsonErrorResponse(502); }
      if (!isPlainObject(doc) || !Array.isArray(doc.views) || !Array.isArray(doc.endpoints)) {
        return jsonErrorResponse(502);
      }

      const matchedEndpointsMap = new Map();
      const matchedViews = [];
      for (const rec of records) {
        const epMatches = doc.endpoints.filter(ep => (
          isPlainObject(ep)
          && ep.id === rec.endpoint
          && ep.enabled === true
          && (rec.audience === null || ep.audience === rec.audience)
        ));
        if (epMatches.length !== 1) return jsonErrorResponse(502);

        const viewMatches = doc.views.filter(view => {
          if (!isPlainObject(view)) return false;
          if (view.endpoint !== rec.endpoint || view.surface_id !== rec.surface_id) return false;
          if (view.enabled !== true) return false;
          if (Object.hasOwn(view, 'admitted') && view.admitted !== true) return false;
          if (rec.audience !== null && view.audience !== rec.audience) {
            return false;
          }
          if (!Array.isArray(view.host_modes) || !modesSupportHostMode(view.host_modes, rec.host_mode)) {
            return false;
          }
          return true;
        });
        if (viewMatches.length !== 1) return jsonErrorResponse(502);

        matchedEndpointsMap.set(epMatches[0].id, epMatches[0]);
        matchedViews.push(viewMatches[0]);
      }

      const filteredDoc = {
        ...doc,
        endpoints: [...matchedEndpointsMap.values()],
        views: matchedViews,
      };
      if (typeof filteredDoc.primary_view === 'string' && !admittedSurfaceSet.has(filteredDoc.primary_view)) {
        delete filteredDoc.primary_view;
      }
      const headers = new Headers(response.headers);
      headers.delete('content-length');
      headers.set('content-type', 'application/json; charset=utf-8');
      return new Response(JSON.stringify(filteredDoc), {
        status: response.status,
        statusText: response.statusText,
        headers,
      });
    }

    return baseFetch(url, init);
  };
}

function wrapStderrForManagedRetryHint(baseStderr, { hostMode, surfacesCsv }) {
  if (!baseStderr || typeof baseStderr.write !== 'function') return baseStderr;
  const extraParts = [];
  if (hostMode) extraParts.push(`--host-mode ${hostMode}`);
  if (surfacesCsv) extraParts.push(`--surfaces ${surfacesCsv}`);
  if (extraParts.length === 0) return baseStderr;
  const extraText = extraParts.join(' ');
  const hintLine = `Managed serve flags to keep on retry: ${extraText}\n`;
  let hinted = false;
  return {
    ...baseStderr,
    get isTTY() { return baseStderr.isTTY; },
    write(chunk, ...rest) {
      const text = typeof chunk === 'string' ? chunk : Buffer.from(chunk).toString('utf8');
      const res = baseStderr.write(chunk, ...rest);
      if (!hinted && /\b(?:EADDRINUSE|in use by another program)\b/i.test(text) && !text.includes(extraText)) {
        hinted = true;
        baseStderr.write(hintLine);
      }
      return res;
    },
  };
}

export function prepareManagedServeRun({ mod, located, payload = {}, ports = {}, env = process.env } = {}) {
  const options = payload.options ?? {};
  const hasHostMode = Object.hasOwn(options, '--host-mode') && options['--host-mode'] !== undefined;
  const hasSurfaces = Object.hasOwn(options, '--surfaces') && options['--surfaces'] !== undefined;

  if (!hasHostMode && !hasSurfaces) {
    return { ok: true, managed: false, options, ports };
  }

  const hostConfig = loadTrustedHostConfig({ env, ports });
  if (!hostConfig.ok) {
    return {
      ok: false,
      managed: true,
      exitCode: hostConfig.exitCode,
      errorCode: hostConfig.errorCode,
      message: hostConfig.message,
    };
  }

  const incompatibleFlag = INCOMPATIBLE_MANAGED_SERVE_FLAGS.find(flag => options[flag] !== undefined);
  const servePresent = options['--serve'] !== undefined && options['--serve'] !== false;
  const plan = planManagedServe({
    serve: servePresent,
    host_mode: hasHostMode ? options['--host-mode'] : undefined,
    surfaces_csv: hasSurfaces ? options['--surfaces'] : undefined,
    client_version: located?.version ?? null,
    supports_mcp_app_preview: typeof mod?.runTry === 'function' && mod.runTry.supportsMcpAppPreview === true,
    supports_interactive_mcp_app: typeof mod?.runTry === 'function' && mod.runTry.supportsInteractiveMcpApp === true,
    supports_embed_host_mode: typeof mod?.runTry === 'function' && mod.runTry.supportsEmbedHostMode === true,
    trust_proxy: options['--trust-proxy'] === true,
    allow_origins: options['--allow-origins'] !== undefined,
    serve_token: options['--serve-token'] !== undefined || options['--serve-header'] !== undefined,
    incompatible_flag: incompatibleFlag,
    trusted_host_config: hostConfig.config,
  });

  if (!plan.ok) {
    return {
      ok: false,
      managed: true,
      exitCode: plan.exit_code,
      errorCode: plan.error_code,
      message: diagnosticForPlanFailure(plan.error_code, {
        hostMode: hasHostMode ? options['--host-mode'] : undefined,
        clientVersion: located?.version ?? null,
      }),
    };
  }

  const nextOptions = { ...options };
  const nextPorts = { ...ports };
  // Never leak a stale mcpApp pin into non-mcp-app modes, and never forward unused --surfaces to runtime-client.
  delete nextPorts.mcpApp;
  delete nextOptions['--surfaces'];

  if (plan.host_mode === 'mcp-app') {
    nextOptions['--host-mode'] = 'mcp-app';
    delete nextOptions.surfaceProfile;
    nextPorts.mcpApp = Object.freeze({ ...plan.mcp_app_pins });
  } else if (plan.host_mode === 'embed') {
    nextOptions['--host-mode'] = 'embed';
    nextOptions.surfaceProfile = {
      ...plan.surface_profile,
      frameAncestors: [...plan.surface_profile.frameAncestors],
    };
  } else {
    if (plan.host_mode === 'web') {
      nextOptions['--host-mode'] = 'web';
    }
    if (plan.surface_profile) {
      nextOptions.surfaceProfile = { ...plan.surface_profile };
    }
  }

  if (plan.host_mode !== 'mcp-app' && Array.isArray(plan.admitted_records) && plan.admitted_records.length > 0) {
    if (typeof nextPorts.fetch !== 'function') {
      return {
        ok: false,
        managed: true,
        exitCode: 5,
        errorCode: 'missing_fetch_transport',
        message: 'Managed surface filtering requires a fetch transport.',
      };
    }
    nextPorts.fetch = withAdmittedSurfaceFilter(nextPorts.fetch, plan.admitted_records);
  }

  nextPorts.stderr = wrapStderrForManagedRetryHint(nextPorts.stderr ?? process.stderr, {
    hostMode: plan.host_mode ?? null,
    surfacesCsv: plan.surfaces?.length ? plan.surfaces.join(',') : null,
  });

  return {
    ok: true,
    managed: true,
    plan,
    options: nextOptions,
    ports: nextPorts,
  };
}
