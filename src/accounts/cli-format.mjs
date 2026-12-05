// Generated from prompts/cli/accounts-cli.prompt.md.
// Quota/table formatting, account display state, JWT decoding, and label derivation helpers.
import { isLocalReauthUnresolved, isReauthRequiredAccount } from './cloud-client.mjs';

const object = x => x !== null && typeof x === 'object' && !Array.isArray(x);

export function formatShortReset(iso) {
  if (typeof iso !== 'string' || !iso.trim()) return '';
  const ms = Date.parse(iso);
  if (!Number.isFinite(ms)) return iso.slice(0, 19);
  return new Date(ms).toISOString().replace(/:\d{2}(?:\.\d+)?Z$/, 'Z');
}

export function computeLeftPercent(usedPct) {
  if (typeof usedPct !== 'number' || !Number.isFinite(usedPct)) return null;
  return Math.min(100, Math.max(0, Math.round(100 - usedPct)));
}

export function formatWindow(pct, resetAt) {
  const left = computeLeftPercent(pct);
  if (left === null) return '-';
  const reset = formatShortReset(resetAt);
  return reset ? `${left}% left (${reset})` : `${left}% left`;
}

export function formatAccountQuotaSummary(acc) {
  const fiveH = formatWindow(acc?.five_hour_used_percent, acc?.five_hour_reset_at);
  const sevenD = formatWindow(acc?.weekly_used_percent, acc?.weekly_reset_at);
  return fiveH === '-' && sevenD === '-' ? '' : ` (5h: ${fiveH}, 7d: ${sevenD})`;
}

export function withLeftPercentFields(entry) {
  if (!object(entry)) return entry;
  return {
    ...entry,
    five_hour_left_percent: computeLeftPercent(entry.five_hour_used_percent),
    weekly_left_percent: computeLeftPercent(entry.weekly_used_percent),
  };
}

export function withLeftPercentActiveMap(activeMap, accounts = []) {
  if (!object(activeMap)) return activeMap;
  const out = {};
  for (const [prov, entry] of Object.entries(activeMap)) {
    const live = accounts.find(account =>
      entry?.account_id && account.account_id === entry.account_id && Object.hasOwn(account, 'quota_as_of'));
    const row = live ? {
      ...entry,
      five_hour_used_percent: live.five_hour_used_percent,
      five_hour_reset_at: live.five_hour_reset_at,
      weekly_used_percent: live.weekly_used_percent,
      weekly_reset_at: live.weekly_reset_at,
      quota_as_of: live.quota_as_of,
      quota_unknown_reasons: live.quota_unknown_reasons,
      ...(live.agy_quota_groups && { agy_quota_groups: live.agy_quota_groups }),
    } : entry;
    out[prov] = withLeftPercentFields(row);
  }
  return out;
}

export function hasUnresolvedLocalReauth(acc, activeEntry = null, localReauth = null) {
  const accId = acc?.account_id;
  if (!accId) return false;
  const refreshedIso = acc?.last_refresh_at ?? acc?.refreshed_at ?? null;
  if (isLocalReauthUnresolved(accId, refreshedIso, localReauth)) return true;
  if (object(localReauth) && object(localReauth[accId])) return false;
  if (activeEntry?.account_id === accId && activeEntry?.state === 'reauth_required') {
    const refreshedMs = refreshedIso ? Date.parse(refreshedIso) : NaN;
    const leasedMs = activeEntry.leased_at ? Date.parse(activeEntry.leased_at) : NaN;
    return !(Number.isFinite(refreshedMs) && Number.isFinite(leasedMs) && refreshedMs > leasedMs);
  }
  return false;
}

export function accountDisplayState(acc, activeEntry = null, localReauth = null) {
  if (isReauthRequiredAccount(acc)) return 'reauth_required';
  const rawState = typeof acc?.state === 'string' && acc.state.trim() ? acc.state.trim() : '';
  if (rawState && rawState !== 'ready') return rawState;
  if (hasUnresolvedLocalReauth(acc, activeEntry, localReauth)) return 'reauth_required';
  return rawState || 'ready';
}

export function sanitizeStatusText(value) {
  if (typeof value !== 'string') return '';
  let out = '';
  for (let i = 0; i < value.length; i += 1) {
    const code = value.charCodeAt(i);
    if (code === 0x1b && value.charCodeAt(i + 1) === 0x5b) {
      i += 2;
      while (i < value.length) {
        const c = value.charCodeAt(i);
        if (c >= 0x40 && c <= 0x7e) break;
        i += 1;
      }
      continue;
    }
    if (code < 0x20 || code === 0x7f) {
      out += ' ';
      continue;
    }
    out += value[i];
  }
  return out.replace(/\s+/g, ' ').trim();
}

export function formatUtcTimestamp(iso) {
  if (typeof iso !== 'string' || !iso.trim()) return '';
  const ms = Date.parse(iso);
  if (!Number.isFinite(ms)) return sanitizeStatusText(iso).slice(0, 19).trimEnd();
  return new Date(ms).toISOString().replace('T', ' ').replace(/:\d{2}(?:\.\d+)?Z$/, ' UTC');
}

export function formatHumanDuration(ms) {
  if (typeof ms !== 'number' || !Number.isFinite(ms) || ms <= 0) return '<1m';
  if (ms < 60_000) return '<1m';
  const totalMinutes = Math.round(ms / 60_000);
  if (totalMinutes < 60) return `${totalMinutes}m`;
  if (totalMinutes < 24 * 60) {
    const hours = Math.floor(totalMinutes / 60);
    const mins = totalMinutes % 60;
    return mins > 0 ? `${hours}h ${mins}m` : `${hours}h`;
  }
  const totalHours = Math.round(ms / 3_600_000);
  const days = Math.floor(totalHours / 24);
  const hours = totalHours % 24;
  return hours > 0 ? `${days}d ${hours}h` : `${days}d`;
}

function formatStatusWindow(pct, resetAt) {
  const left = computeLeftPercent(pct);
  if (left === null) return null;
  const reset = formatUtcTimestamp(resetAt);
  return reset ? `${left}% left (resets ${reset})` : `${left}% left`;
}

export function formatStatusQuota(fiveHourUsed, fiveHourResetAt, weeklyUsed, weeklyResetAt) {
  const fiveH = formatStatusWindow(fiveHourUsed, fiveHourResetAt);
  const sevenD = formatStatusWindow(weeklyUsed, weeklyResetAt);
  if (fiveH === null && sevenD === null) return '-';
  return `5h ${fiveH ?? '-'} | 7d ${sevenD ?? '-'}`;
}

export function formatSeatAccess(source) {
  if (!object(source)) return '';
  const ownerLogin = sanitizeStatusText(source.owner_login);
  if (typeof source.is_owner === 'boolean') {
    const kind = source.is_owner ? 'owner' : 'shared';
    return ownerLogin ? `${kind} (${ownerLogin})` : kind;
  }
  if (typeof source.shared === 'boolean') {
    const kind = source.shared ? 'shared' : 'owner';
    return ownerLogin ? `${kind} (${ownerLogin})` : kind;
  }
  return '';
}

export function formatExpiryRemaining(iso, nowMs) {
  if (typeof iso !== 'string' || !iso.trim()) return 'unknown';
  const expMs = Date.parse(iso);
  if (!Number.isFinite(expMs)) return sanitizeStatusText(iso) || 'unknown';
  const remainingMs = expMs - nowMs;
  return remainingMs <= 0 ? 'expired' : `valid (${formatHumanDuration(remainingMs)} left)`;
}

export function decodeJwtPayload(jwt) {
  if (typeof jwt !== 'string') return null;
  const parts = jwt.split('.');
  if (parts.length < 2) return null;
  try { return JSON.parse(Buffer.from(parts[1], 'base64url').toString('utf8')); } catch { return null; }
}

export function detectCodexPlan(authJson) {
  const payload = decodeJwtPayload(authJson?.tokens?.id_token) ?? decodeJwtPayload(authJson?.tokens?.access_token);
  const plan = payload?.['https://api.openai.com/auth']?.chatgpt_plan_type ?? payload?.chatgpt_plan_type ?? authJson?.plan;
  return typeof plan === 'string' && plan.trim() ? plan.trim().toLowerCase() : 'pro';
}

export function sanitizeLabel(raw, fallback) {
  const cleaned = String(raw ?? '').trim().toLowerCase().replace(/[^a-z0-9._-]+/g, '-').replace(/^-+|-+$/g, '').slice(0, 48);
  return cleaned || fallback;
}

export function extractCodexEmail(authJson) {
  const payload = decodeJwtPayload(authJson?.tokens?.id_token) ?? decodeJwtPayload(authJson?.tokens?.access_token);
  return typeof payload?.email === 'string' && payload.email.trim() ? payload.email.trim() : '';
}

export function deriveEmailBaseLabel(authJson) {
  const email = extractCodexEmail(authJson);
  return sanitizeLabel(email ? email.split('@')[0] : '', '');
}

export function defaultAccountLabel(provider, authJson = null) {
  if (provider === 'codex') {
    const slug = deriveEmailBaseLabel(authJson);
    if (slug) return slug;
  }
  return `${provider}-main`;
}

export function nextDisambiguatedLabel(baseLabel, usedLabels, startSuffix = 2) {
  const cleanBase = sanitizeLabel(baseLabel, 'account');
  if (!usedLabels.has(cleanBase.toLowerCase())) return cleanBase;
  let idx = Math.max(2, startSuffix);
  while (usedLabels.has(`${cleanBase}-${idx}`.toLowerCase())) idx += 1;
  return `${cleanBase}-${idx}`;
}
