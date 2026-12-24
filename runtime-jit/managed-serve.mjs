// Prompt: prompts/cli/runtime-seam.prompt.md

import { lstatSync, readFileSync } from 'node:fs';
import { isAbsolute, resolve } from 'node:path';

export const VALID_HOST_MODES = Object.freeze(['mcp-app', 'web', 'embed']);
export const TRUSTED_HOST_CONFIG_ENV = 'PDD_TRUSTED_HOST_CONFIG';
export const TRUSTED_HOST_CONFIG_FILE_ENV = 'PDD_TRUSTED_HOST_CONFIG_FILE';

const IDENTIFIER_RE = /^[A-Za-z0-9_][A-Za-z0-9_.:-]{0,127}$/;
const STABLE_SEMVER_RE = /^(\d+)\.(\d+)\.(\d+)$/;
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
]);

function isPlainObject(value) {
  if (value === null || typeof value !== 'object' || Array.isArray(value)) return false;
  const proto = Object.getPrototypeOf(value);
  return proto === Object.prototype || proto === null;
}

function isIdentifier(value) {
  return typeof value === 'string' && IDENTIFIER_RE.test(value);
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
    if (!trimmed) {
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

function viewSurfaceId(view) {
  if (!isPlainObject(view)) return null;
  const raw = view.surfaceId ?? view.surface_id;
  return typeof raw === 'string' && raw.trim() ? raw.trim() : null;
}

function viewHostModes(view) {
  const raw = view?.hostModes ?? view?.host_modes;
  if (raw === undefined) return null;
  if (!Array.isArray(raw)) return [];
  return raw.filter(item => typeof item === 'string');
}

function viewSupportsHostMode(view, hostMode) {
  const modes = viewHostModes(view);
  if (modes === null) return true;
  if (hostMode === 'mcp-app') {
    return modes.some(mode => mode === 'mcp-app' || mode === 'mcp_app');
  }
  return modes.includes(hostMode);
}

function viewFrameAncestors(view) {
  const raw = view?.frameAncestors ?? view?.frame_ancestors;
  if (raw === undefined) return null;
  return normalizeOriginList(raw) ?? [];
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
  const allowedRaw = config?.allowedOrigins ?? config?.allowed_origins;
  if (allowedRaw !== undefined) {
    const origins = normalizeOriginList(allowedRaw);
    if (!origins) return { ok: false, profile: null };
    profile.allowedOrigins = origins;
    hasOptional = true;
  }
  const navRaw = config?.allowNavigationPaths ?? config?.allow_navigation_paths;
  if (navRaw !== undefined) {
    const paths = normalizeNavigationPaths(navRaw);
    if (!paths) return { ok: false, profile: null };
    profile.allowNavigationPaths = paths;
    hasOptional = true;
  }
  const timeoutRaw = config?.requestTimeoutMs ?? config?.request_timeout_ms;
  if (timeoutRaw !== undefined) {
    if (!Number.isInteger(timeoutRaw) || timeoutRaw < 1 || timeoutRaw > 120_000) {
      return { ok: false, profile: null };
    }
    profile.requestTimeoutMs = timeoutRaw;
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
    const sid = viewSurfaceId(view);
    if (!sid) continue;
    const list = bySurface.get(sid) ?? [];
    list.push(view);
    bySurface.set(sid, list);
  }

  if (requestedSurfaces && requestedSurfaces.length > 0) {
    const matchedViews = [];
    for (const sid of requestedSurfaces) {
      const candidates = bySurface.get(sid) ?? [];
      if (candidates.length === 0) {
        return { ok: false, error_code: 'surface_not_admitted', exit_code: 2 };
      }
      if (candidates.length > 1) {
        return { ok: false, error_code: 'ambiguous_selection', exit_code: 2 };
      }
      const view = candidates[0];
      if (!isViewAdmitted(view)) {
        return { ok: false, error_code: 'surface_not_admitted', exit_code: 2 };
      }
      if (hostAudience !== undefined && view.audience !== undefined && view.audience !== hostAudience) {
        return { ok: false, error_code: 'mismatched_audience', exit_code: 2 };
      }
      if (hostMode && !viewSupportsHostMode(view, hostMode)) {
        return { ok: false, error_code: 'unsupported_host_mode', exit_code: 2 };
      }
      if (requiredFrameAncestors) {
        const viewOrigins = viewFrameAncestors(view);
        if (viewOrigins !== null) {
          const allowedSet = new Set(viewOrigins);
          if (!requiredFrameAncestors.every(origin => allowedSet.has(origin))) {
            return { ok: false, error_code: 'frame_origin_not_allowed', exit_code: 2 };
          }
        }
      }
      matchedViews.push({ sid, view });
    }
    return { ok: true, admitted: matchedViews.map(item => item.sid), views: matchedViews.map(item => item.view) };
  }

  const admitted = [];
  const admittedViews = [];
  const seen = new Set();
  for (const view of views) {
    const sid = viewSurfaceId(view);
    if (!sid || !isViewAdmitted(view)) continue;
    if (hostAudience !== undefined && view.audience !== undefined && view.audience !== hostAudience) continue;
    if (hostMode && !viewSupportsHostMode(view, hostMode)) continue;
    if (requiredFrameAncestors) {
      const viewOrigins = viewFrameAncestors(view);
      if (viewOrigins !== null) {
        const allowedSet = new Set(viewOrigins);
        if (!requiredFrameAncestors.every(origin => allowedSet.has(origin))) continue;
      }
    }
    if (seen.has(sid)) {
      return { ok: false, error_code: 'ambiguous_selection', exit_code: 2 };
    }
    seen.add(sid);
    admitted.push(sid);
    admittedViews.push(view);
  }
  if (admitted.length === 0) {
    return { ok: false, error_code: 'surface_not_admitted', exit_code: 2 };
  }
  return { ok: true, admitted, views: admittedViews };
}

export function planManagedServe(input = {}) {
  const {
    serve,
    host_mode: rawHostMode,
    surfaces_csv: rawSurfacesCsv,
    client_version: clientVersion,
    supports_mcp_app_preview: supportsMcpAppPreview,
    supports_interactive_mcp_app: supportsInteractiveMcpApp,
    trust_proxy: trustProxy,
    allow_origins: allowOrigins,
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
      || (isPlainObject(trustedHostConfig) && Object.hasOwn(trustedHostConfig, 'surfaceProfile') && trustedHostConfig.surfaceProfile !== undefined)
    ) {
      return failPlan('isolated_listener_required', 2);
    }
    if (surfaces && surfaces.length > 1) {
      return failPlan('ambiguous_selection', 2);
    }
    if (!isPlainObject(trustedHostConfig)) {
      return failPlan('missing_pin', 2);
    }

    const pinBase = isPlainObject(trustedHostConfig.mcpApp)
      ? trustedHostConfig.mcpApp
      : trustedHostConfig;
    const hostAudience = typeof trustedHostConfig.audience === 'string' ? trustedHostConfig.audience : undefined;
    const pinSurfaceId = typeof (pinBase.surfaceId ?? pinBase.surface_id) === 'string'
      ? String(pinBase.surfaceId ?? pinBase.surface_id).trim()
      : undefined;

    if (surfaces && surfaces.length === 1 && pinSurfaceId && surfaces[0] !== pinSurfaceId) {
      return failPlan('ambiguous_selection', 2);
    }
    const requestedSurfaceId = surfaces?.[0] ?? pinSurfaceId;

    let selectedView = null;
    if (Object.hasOwn(trustedHostConfig, 'views')) {
      if (!Array.isArray(trustedHostConfig.views)) {
        return failPlan('missing_pin', 2);
      }
      const allViews = trustedHostConfig.views;
      if (requestedSurfaceId) {
        const matches = allViews.filter(v => viewSurfaceId(v) === requestedSurfaceId);
        if (matches.length === 0) return failPlan('surface_not_admitted', 2);
        if (matches.length > 1) return failPlan('ambiguous_selection', 2);
        const view = matches[0];
        if (!isViewAdmitted(view)) return failPlan('surface_not_admitted', 2);
        if (hostAudience !== undefined && view.audience !== undefined && view.audience !== hostAudience) {
          return failPlan('mismatched_audience', 2);
        }
        if (!viewSupportsHostMode(view, 'mcp-app')) {
          return failPlan('unsupported_host_mode', 2);
        }
        selectedView = view;
      } else {
        const admittedCandidates = [];
        for (const view of allViews) {
          if (!isViewAdmitted(view)) continue;
          if (!viewSupportsHostMode(view, 'mcp-app')) continue;
          if (hostAudience !== undefined && view.audience !== undefined && view.audience !== hostAudience) {
            return failPlan('mismatched_audience', 2);
          }
          admittedCandidates.push(view);
        }
        if (admittedCandidates.length === 0) return failPlan('surface_not_admitted', 2);
        if (admittedCandidates.length > 1) return failPlan('ambiguous_selection', 2);
        selectedView = admittedCandidates[0];
      }
    }

    const hostOrigin = selectedView?.hostOrigin ?? pinBase.hostOrigin ?? trustedHostConfig.hostOrigin;
    const endpoint = selectedView?.endpoint ?? pinBase.endpoint ?? trustedHostConfig.endpoint;
    const surfaceId = viewSurfaceId(selectedView) ?? requestedSurfaceId;
    const audience = selectedView?.audience ?? pinBase.audience ?? hostAudience;
    const principalSessionId = selectedView?.principal_session_id
      ?? pinBase.principal_session_id
      ?? trustedHostConfig.principal_session_id;
    const rawActions = selectedView?.actions !== undefined
      ? selectedView.actions
      : (pinBase.actions !== undefined ? pinBase.actions : trustedHostConfig.actions);

    if (hostAudience !== undefined && audience !== undefined && hostAudience !== audience) {
      return failPlan('mismatched_audience', 2);
    }
    if (
      !isMcpAppOrigin(hostOrigin)
      || !isIdentifier(endpoint)
      || !isIdentifier(surfaceId)
      || !isIdentifier(audience)
      || !isIdentifier(principalSessionId)
    ) {
      return failPlan('missing_pin', 2);
    }
    const actionsCheck = validatePreviewActions(rawActions);
    if (!actionsCheck.ok) return failPlan('missing_pin', 2);

    if (selectedView) {
      const viewOrigins = viewFrameAncestors(selectedView);
      if (viewOrigins !== null && !viewOrigins.includes(hostOrigin)) {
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
      exit_code: 0,
    };
  }

  if (hostMode === 'embed') {
    if (!isPlainObject(trustedHostConfig)) {
      return failPlan('missing_pin', 2);
    }
    if (surfaces && surfaces.length > 0 && !Array.isArray(trustedHostConfig.views)) {
      return failPlan('missing_pin', 2);
    }
    const hostAudience = typeof trustedHostConfig.audience === 'string' ? trustedHostConfig.audience : undefined;
    const rawHostFrames = trustedHostConfig.frameAncestors
      ?? trustedHostConfig.frame_ancestors
      ?? trustedHostConfig.surfaceProfile?.frameAncestors;
    let frameAncestors = rawHostFrames !== undefined ? normalizeOriginList(rawHostFrames) : null;

    let admittedSurfaces = surfaces ? [...surfaces] : [];
    if (Object.hasOwn(trustedHostConfig, 'views')) {
      const viewResult = validateMultiSurfaceViews(trustedHostConfig.views, {
        requestedSurfaces: surfaces,
        hostMode: 'embed',
        hostAudience,
        requiredFrameAncestors: frameAncestors,
      });
      if (!viewResult.ok) return failPlan(viewResult.error_code, viewResult.exit_code);
      admittedSurfaces = viewResult.admitted;
      if (!frameAncestors) {
        let intersection = null;
        for (const view of viewResult.views) {
          const origins = viewFrameAncestors(view);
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
      exit_code: 0,
    };
  }

  // hostMode === 'web' or surfaces-only without --host-mode
  if (surfaces && surfaces.length > 0) {
    if (!isPlainObject(trustedHostConfig) || !Array.isArray(trustedHostConfig.views)) {
      return failPlan('missing_pin', 2);
    }
  }
  let admittedSurfaces = surfaces ? [...surfaces] : [];
  let surfaceProfile;
  if (isPlainObject(trustedHostConfig)) {
    const hostAudience = typeof trustedHostConfig.audience === 'string' ? trustedHostConfig.audience : undefined;
    if (Object.hasOwn(trustedHostConfig, 'views')) {
      const viewResult = validateMultiSurfaceViews(trustedHostConfig.views, {
        requestedSurfaces: surfaces,
        hostMode,
        hostAudience,
        requiredFrameAncestors: null,
      });
      if (!viewResult.ok) return failPlan(viewResult.error_code, viewResult.exit_code);
      admittedSurfaces = viewResult.admitted;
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
    exit_code: 0,
  };
}

export function loadTrustedHostConfig({ env = process.env, ports = {}, cwd = process.cwd() } = {}) {
  const inlineRaw = typeof env?.[TRUSTED_HOST_CONFIG_ENV] === 'string'
    ? env[TRUSTED_HOST_CONFIG_ENV].trim()
    : '';
  const fileRaw = typeof env?.[TRUSTED_HOST_CONFIG_FILE_ENV] === 'string'
    ? env[TRUSTED_HOST_CONFIG_FILE_ENV].trim()
    : '';

  if (inlineRaw && fileRaw) {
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

  if (inlineRaw) {
    let parsed;
    try {
      parsed = JSON.parse(inlineRaw);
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

  if (fileRaw) {
    const fullPath = isAbsolute(fileRaw) ? fileRaw : resolve(cwd, fileRaw);
    let stat;
    try {
      stat = lstatSync(fullPath);
    } catch {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_FILE_ENV} could not be read.`,
      };
    }
    if (stat.isSymbolicLink() || !stat.isFile()) {
      return {
        ok: false,
        exitCode: 2,
        errorCode: 'missing_pin',
        message: `${TRUSTED_HOST_CONFIG_FILE_ENV} must point to a regular non-symlink file.`,
      };
    }
    let parsed;
    try {
      parsed = JSON.parse(readFileSync(fullPath, 'utf8'));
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
  }

  return { ok: true, config: undefined };
}

function diagnosticForPlanFailure(errorCode, { hostMode, clientVersion }) {
  const ver = typeof clientVersion === 'string' && clientVersion.trim() ? ` (${clientVersion.trim()})` : '';
  switch (errorCode) {
    case 'invalid_host_mode':
      return 'Invalid --host-mode value. Expected: mcp-app, web, embed. Run pdd . --help.';
    case 'invalid_surfaces':
      return 'Invalid --surfaces value. Expected a non-empty comma-separated list of surface names with no empty items. Run pdd . --help.';
    case 'serve_required':
      return '--host-mode and --surfaces require --serve.';
    case 'incompatible_flags':
      return '--host-mode and --surfaces cannot be combined with non-serve direct execution options.';
    case 'unsupported_runtime_client_version':
      return `The loaded @promptdriven/runtime-client${ver} does not support managed preview serve (requires >= 2.6.0). Run \`pdd update\` or update @promptdriven/runtime-client.`;
    case 'missing_mcp_app_capability':
      return `The loaded @promptdriven/runtime-client${ver} does not advertise MCP App preview capabilities (missing runTry.supportsMcpAppPreview === true and runTry.supportsInteractiveMcpApp === true). Run \`pdd update\` or update @promptdriven/runtime-client.`;
    case 'isolated_listener_required':
      return '--host-mode mcp-app requires an isolated listener (omit --trust-proxy, --allow-origins, and surfaceProfile).';
    case 'missing_pin':
      if (hostMode === 'embed') {
        return '--host-mode embed requires trusted host frameAncestors origins (and views when --surfaces is set) via PDD_TRUSTED_HOST_CONFIG or PDD_TRUSTED_HOST_CONFIG_FILE.';
      }
      if (hostMode === 'mcp-app') {
        return '--host-mode mcp-app requires valid trusted host pins (hostOrigin, endpoint, surfaceId, audience, principal_session_id via PDD_TRUSTED_HOST_CONFIG or PDD_TRUSTED_HOST_CONFIG_FILE).';
      }
      return '--surfaces requires a trusted host config with admitted views (set PDD_TRUSTED_HOST_CONFIG or PDD_TRUSTED_HOST_CONFIG_FILE) so unselected surfaces are never exposed.';
    case 'mismatched_audience':
      return 'Refused managed serve startup: requested surface or pin audience does not match the trusted host audience.';
    case 'surface_not_admitted':
      return 'Refused managed serve startup: requested surface is excluded or not admitted by the trusted host configuration.';
    case 'unsupported_host_mode':
      return `Refused managed serve startup: requested surface does not allow --host-mode ${hostMode ?? 'selected'}.`;
    case 'frame_origin_not_allowed':
      return 'Refused managed serve startup: trusted host frame origin is not permitted by the admitted surface frameAncestors.';
    case 'ambiguous_selection':
      return 'Refused managed serve startup: ambiguous surface selection (MCP App preview requires a single unambiguous admitted surface).';
    default:
      return `Refused managed serve startup (${errorCode}).`;
  }
}

export function withAdmittedSurfaceFilter(baseFetch, admittedSurfaces) {
  if (typeof baseFetch !== 'function' || !Array.isArray(admittedSurfaces) || admittedSurfaces.length === 0) {
    return baseFetch;
  }
  const admittedSet = new Set(admittedSurfaces);
  return async function filteredSurfaceFetch(url, init) {
    let pathname = '';
    try {
      pathname = new URL(typeof url === 'string' ? url : String(url)).pathname;
    } catch {
      pathname = String(url ?? '');
    }
    const viewOrSlotMatch = /\/api\/surfaces\/(?:views|slots)\/([^/?#]+)/.exec(pathname);
    if (viewOrSlotMatch) {
      let requestedSurface;
      try {
        requestedSurface = decodeURIComponent(viewOrSlotMatch[1]);
      } catch {
        requestedSurface = viewOrSlotMatch[1];
      }
      if (!admittedSet.has(requestedSurface)) {
        return new Response(JSON.stringify({ error: { code: 'surface-unavailable' } }), {
          status: 404,
          headers: { 'content-type': 'application/json; charset=utf-8' },
        });
      }
    }
    const response = await baseFetch(url, init);
    if (!/\/api\/surfaces\/discovery\/?$/.test(pathname) || !response || response.status !== 200) {
      return response;
    }
    let bodyText;
    try {
      bodyText = await response.clone().text();
    } catch {
      return response;
    }
    let doc;
    try {
      doc = JSON.parse(bodyText);
    } catch {
      return response;
    }
    if (!isPlainObject(doc) || !Array.isArray(doc.views)) {
      return response;
    }
    const filteredViews = doc.views.filter(view => {
      const sid = viewSurfaceId(view);
      return sid !== null && admittedSet.has(sid);
    });
    const allowedEndpoints = new Set(filteredViews.map(v => v?.endpoint).filter(Boolean));
    const filteredEndpoints = Array.isArray(doc.endpoints)
      ? doc.endpoints.filter(ep => allowedEndpoints.has(ep?.id))
      : doc.endpoints;
    const filteredDoc = {
      ...doc,
      views: filteredViews,
      endpoints: filteredEndpoints,
    };
    if (typeof filteredDoc.primary_view === 'string' && !admittedSet.has(filteredDoc.primary_view)) {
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
  };
}

export function prepareManagedServeRun({ mod, located, payload = {}, ports = {}, env = process.env } = {}) {
  const options = payload.options ?? {};
  const hasHostMode = Object.hasOwn(options, '--host-mode') && options['--host-mode'] !== undefined;
  const hasSurfaces = Object.hasOwn(options, '--surfaces') && options['--surfaces'] !== undefined;

  if (!hasHostMode && !hasSurfaces) {
    return { ok: true, managed: false, options, ports };
  }

  const hostConfig = loadTrustedHostConfig({ env, ports, cwd: payload.cwd ?? process.cwd() });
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
    trust_proxy: options['--trust-proxy'] === true,
    allow_origins: options['--allow-origins'] !== undefined,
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
  // Never leak a stale mcpApp pin into non-mcp-app modes (try-http.mjs refuses mcpApp outside mcp-app).
  delete nextPorts.mcpApp;

  if (plan.surfaces && plan.surfaces.length > 0) {
    nextOptions['--surfaces'] = plan.surfaces.join(',');
  }

  if (plan.host_mode === 'mcp-app') {
    nextOptions['--host-mode'] = 'mcp-app';
    delete nextOptions.surfaceProfile;
    const frozenPins = Object.freeze({ ...plan.mcp_app_pins });
    nextPorts.mcpApp = frozenPins;
    nextPorts.managedHost = Object.freeze({
      hostMode: 'mcp-app',
      surfaces: Object.freeze([...plan.admitted_surfaces]),
      mcpAppPins: frozenPins,
    });
  } else if (plan.host_mode === 'embed') {
    // @promptdriven/runtime-client 2.6.x enforces options['--host-mode'] in ('web' | 'mcp-app')
    // while try-http.mjs configures embed framing via options.surfaceProfile.mode === 'embed'.
    if (mod?.runTry?.supportsEmbedHostMode === true) {
      nextOptions['--host-mode'] = 'embed';
    } else {
      delete nextOptions['--host-mode'];
    }
    const frozenProfile = Object.freeze({
      ...plan.surface_profile,
      frameAncestors: Object.freeze([...plan.surface_profile.frameAncestors]),
    });
    nextOptions.surfaceProfile = {
      ...plan.surface_profile,
      frameAncestors: [...plan.surface_profile.frameAncestors],
    };
    nextPorts.managedHost = Object.freeze({
      hostMode: 'embed',
      surfaces: Object.freeze([...(plan.admitted_surfaces ?? [])]),
      surfaceProfile: frozenProfile,
    });
  } else {
    if (plan.host_mode === 'web') {
      nextOptions['--host-mode'] = 'web';
    }
    if (plan.surface_profile) {
      nextOptions.surfaceProfile = { ...plan.surface_profile };
    }
    nextPorts.managedHost = Object.freeze({
      ...(plan.host_mode ? { hostMode: plan.host_mode } : {}),
      surfaces: Object.freeze([...(plan.admitted_surfaces ?? [])]),
      ...(plan.surface_profile ? { surfaceProfile: Object.freeze({ ...plan.surface_profile }) } : {}),
    });
  }

  if (plan.host_mode !== 'mcp-app' && Array.isArray(plan.admitted_surfaces) && plan.admitted_surfaces.length > 0) {
    if (typeof nextPorts.fetch === 'function') {
      nextPorts.fetch = withAdmittedSurfaceFilter(nextPorts.fetch, plan.admitted_surfaces);
    }
  }

  return {
    ok: true,
    managed: true,
    plan,
    options: nextOptions,
    ports: nextPorts,
  };
}
