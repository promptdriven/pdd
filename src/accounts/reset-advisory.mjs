// Generated from prompts/cli/accounts-cli.prompt.md.
// Read-only Codex reset-credit normalization, billing health, 24h/3h/45m expiry alerts,
// and advisory-only next-reset optimizer math (zero network calls, zero spend risk).
import {
  computeLeftPercent,
  formatHumanDuration,
  formatUtcTimestamp,
  sanitizeStatusText,
} from './cli-format.mjs';

const object = x => x !== null && typeof x === 'object' && !Array.isArray(x);

export const RESET_EXPIRY_THRESHOLDS_MS = Object.freeze({
  critical45m: 45 * 60 * 1000,
  urgent3h: 3 * 60 * 60 * 1000,
  warning24h: 24 * 60 * 60 * 1000,
});

const NATURAL_RESET_SOON_MS = 2 * 60 * 60 * 1000;

function parseTimestampMs(raw) {
  if (typeof raw === 'number' && Number.isFinite(raw) && raw > 0) {
    return raw < 1e11 ? Math.round(raw * 1000) : Math.round(raw);
  }
  if (typeof raw === 'string') {
    const trimmed = raw.trim();
    if (!trimmed) return null;
    if (/^\d+(?:\.\d+)?$/.test(trimmed)) {
      const num = Number(trimmed);
      if (Number.isFinite(num) && num > 0) return num < 1e11 ? Math.round(num * 1000) : Math.round(num);
      return null;
    }
    const ms = Date.parse(trimmed);
    return Number.isFinite(ms) ? ms : null;
  }
  return null;
}

function parseNonNegInt(raw) {
  if (typeof raw === 'number' && Number.isFinite(raw) && raw >= 0) return Math.floor(raw);
  if (typeof raw === 'string' && /^\d+$/.test(raw.trim())) return Number.parseInt(raw.trim(), 10);
  return null;
}

function clampUsedPercent(raw) {
  if (typeof raw !== 'number' || !Number.isFinite(raw)) return null;
  return Math.min(100, Math.max(0, Math.round(raw)));
}

function sanitizeCreditEntry(raw, nowMs) {
  if (!object(raw)) return null;
  const rawStatus = typeof raw.status === 'string' && raw.status.trim()
    ? sanitizeStatusText(raw.status).toLowerCase()
    : 'available';
  if (rawStatus !== 'available') return null;
  if (raw.is_supported_by_plan === false) return null;

  const expMs = parseTimestampMs(raw.expires_at ?? raw.expiry_at ?? raw.expiration_at);
  if (expMs !== null && expMs <= nowMs) return null;

  const id = typeof raw.id === 'string' && raw.id.trim() ? sanitizeStatusText(raw.id) : null;
  const title = typeof raw.title === 'string' && raw.title.trim() ? sanitizeStatusText(raw.title) : null;
  const resetType = typeof raw.reset_type === 'string' && raw.reset_type.trim()
    ? sanitizeStatusText(raw.reset_type)
    : null;
  const expiresInMs = expMs !== null ? Math.max(0, expMs - nowMs) : null;

  return {
    id,
    expires_at: expMs !== null ? new Date(expMs).toISOString() : null,
    expires_in_ms: expiresInMs,
    expires_in: expiresInMs !== null ? formatHumanDuration(expiresInMs) : null,
    status: 'available',
    ...(title ? { title } : {}),
    ...(resetType ? { reset_type: resetType } : {}),
    _expMs: expMs,
  };
}

export function extractAccountResetCredits(account, nowMs = Date.now()) {
  if (!object(account)) {
    return {
      known: false,
      available_count: null,
      earliest_expires_at: null,
      earliest_expires_in_ms: null,
      earliest_expires_in: null,
      credits: [],
    };
  }

  const rcObj = object(account.reset_credits) ? account.reset_credits : null;
  const rlObj = object(account.rate_limit_reset_credits) ? account.rate_limit_reset_credits : null;
  const rawList = Array.isArray(account.reset_credits)
    ? account.reset_credits
    : Array.isArray(rcObj?.credits)
      ? rcObj.credits
      : Array.isArray(rlObj?.credits)
        ? rlObj.credits
        : null;

  const explicitCount = parseNonNegInt(
    rcObj?.available_count
      ?? rcObj?.count
      ?? account.reset_credits_available
      ?? account.reset_credits_count
      ?? rlObj?.available_count
      ?? rlObj?.applicable_available_count,
  );
  const flatExpiryRaw =
    rcObj?.earliest_expires_at
    ?? rcObj?.next_expires_at
    ?? rcObj?.expires_at
    ?? account.earliest_reset_credit_expires_at
    ?? account.next_reset_credit_expires_at
    ?? account.reset_credit_expires_at
    ?? rlObj?.next_expires_at
    ?? rlObj?.expires_at
    ?? null;
  const flatExpMs = parseTimestampMs(flatExpiryRaw);

  const hasAnyField =
    rawList !== null
    || explicitCount !== null
    || flatExpiryRaw !== null
    || rcObj !== null
    || rlObj !== null;

  if (!hasAnyField) {
    return {
      known: false,
      available_count: null,
      earliest_expires_at: null,
      earliest_expires_in_ms: null,
      earliest_expires_in: null,
      credits: [],
    };
  }

  if (rawList !== null) {
    const cleaned = rawList
      .map(entry => sanitizeCreditEntry(entry, nowMs))
      .filter(Boolean)
      .sort((a, b) => {
        const aHas = a._expMs !== null ? 0 : 1;
        const bHas = b._expMs !== null ? 0 : 1;
        if (aHas !== bHas) return aHas - bHas;
        if (a._expMs !== null && b._expMs !== null && a._expMs !== b._expMs) return a._expMs - b._expMs;
        return String(a.id ?? '').localeCompare(String(b.id ?? ''));
      })
      .map(({ _expMs: _ignore, ...rest }) => rest);

    const earliest = cleaned.find(c => c.expires_at !== null) ?? null;
    const earliestExpAt = earliest?.expires_at ?? (cleaned.length > 0 && flatExpMs !== null && flatExpMs > nowMs ? new Date(flatExpMs).toISOString() : null);
    const earliestInMs = earliest?.expires_in_ms ?? (earliestExpAt ? Math.max(0, Date.parse(earliestExpAt) - nowMs) : null);

    return {
      known: true,
      available_count: cleaned.length,
      earliest_expires_at: earliestExpAt,
      earliest_expires_in_ms: earliestInMs,
      earliest_expires_in: earliestInMs !== null ? formatHumanDuration(earliestInMs) : null,
      credits: cleaned,
    };
  }

  let count = explicitCount ?? (flatExpMs !== null && flatExpMs > nowMs ? 1 : 0);
  let earliestExpAt = null;
  let earliestInMs = null;
  if (flatExpMs !== null) {
    if (flatExpMs > nowMs && count > 0) {
      earliestExpAt = new Date(flatExpMs).toISOString();
      earliestInMs = Math.max(0, flatExpMs - nowMs);
    } else if (flatExpMs <= nowMs && count === 1) {
      count = 0;
    }
  }

  return {
    known: true,
    available_count: count,
    earliest_expires_at: earliestExpAt,
    earliest_expires_in_ms: earliestInMs,
    earliest_expires_in: earliestInMs !== null ? formatHumanDuration(earliestInMs) : null,
    credits: [],
  };
}

export function extractAccountBillingStatus(account) {
  if (!object(account)) {
    return { known: false, plan: null, status: null, has_issue: false, detail: null };
  }
  const billingObj = object(account.billing) ? account.billing : null;
  const rawPlan = account.plan ?? account.plan_type ?? billingObj?.plan ?? billingObj?.plan_type ?? null;
  const plan = typeof rawPlan === 'string' && rawPlan.trim()
    ? sanitizeStatusText(rawPlan).toLowerCase()
    : null;

  const rawStatus =
    billingObj?.payment_status
    ?? billingObj?.status
    ?? account.payment_status
    ?? account.billing_status
    ?? account.subscription_status
    ?? null;
  const cleanRawStatus = typeof rawStatus === 'string' && rawStatus.trim()
    ? sanitizeStatusText(rawStatus).toLowerCase()
    : '';

  const flagPaymentFailed = account.payment_failed === true || billingObj?.payment_failed === true;
  const flagPastDue = account.past_due === true || billingObj?.past_due === true;
  const flagUnpaid = account.unpaid === true || billingObj?.unpaid === true;
  const flagBillingIssue = account.billing_issue === true || billingObj?.has_issue === true || billingObj?.billing_issue === true;

  const rawDetail =
    billingObj?.detail
    ?? billingObj?.message
    ?? billingObj?.issue
    ?? account.billing_issue_message
    ?? account.payment_error
    ?? null;
  const detail = typeof rawDetail === 'string' && rawDetail.trim()
    ? sanitizeStatusText(rawDetail)
    : null;

  let status = null;
  let hasIssue = false;

  if (flagPaymentFailed || /(?:payment[_ -]?failed|card[_ -]?declined|declined|billing[_ -]?failed|^failed$)/i.test(cleanRawStatus)) {
    status = 'payment_failed';
    hasIssue = true;
  } else if (flagPastDue || /(?:past[_ -]?due|overdue|delinquent|grace[_ -]?period)/i.test(cleanRawStatus)) {
    status = 'past_due';
    hasIssue = true;
  } else if (flagUnpaid || /(?:unpaid|incomplete(?:_expired)?)/i.test(cleanRawStatus)) {
    status = 'unpaid';
    hasIssue = true;
  } else if (/(?:cancel(?:ed|led)|expired|suspended|disabled|deactivated)/i.test(cleanRawStatus)) {
    status = 'canceled';
    hasIssue = true;
  } else if (flagBillingIssue || /(?:issue|error|action[_ -]?required|invalid|blocked|problem)/i.test(cleanRawStatus)) {
    status = 'issue';
    hasIssue = true;
  } else if (/^(?:active|ok|paid|healthy|trialing|current|good[_ -]?standing)$/.test(cleanRawStatus)) {
    status = 'active';
    hasIssue = false;
  } else if (cleanRawStatus) {
    status = cleanRawStatus;
    hasIssue = false;
  }

  const effectiveDetail = hasIssue ? detail : null;
  const known = Boolean(status !== null || hasIssue);
  return { known, plan, status, has_issue: hasIssue, detail: effectiveDetail };
}

function isAccountResettableNow(account, state) {
  const fiveHUsed = clampUsedPercent(account?.five_hour_used_percent);
  const weeklyUsed = clampUsedPercent(account?.weekly_used_percent);
  return state === 'cooling' || (fiveHUsed !== null && fiveHUsed >= 100) || (weeklyUsed !== null && weeklyUsed >= 100);
}

function classifyExpiryTier(expiresInMs) {
  if (typeof expiresInMs !== 'number' || !Number.isFinite(expiresInMs) || expiresInMs <= 0) return null;
  if (expiresInMs <= RESET_EXPIRY_THRESHOLDS_MS.critical45m) return { tier: '45m', severity: 'critical' };
  if (expiresInMs <= RESET_EXPIRY_THRESHOLDS_MS.urgent3h) return { tier: '3h', severity: 'urgent' };
  if (expiresInMs <= RESET_EXPIRY_THRESHOLDS_MS.warning24h) return { tier: '24h', severity: 'warning' };
  return null;
}

export function evaluateResetExpiryAlerts(accounts, nowMs = Date.now()) {
  if (!Array.isArray(accounts) || accounts.length === 0) return [];
  const alerts = [];

  for (const acc of accounts) {
    if (!object(acc)) continue;
    const state = sanitizeStatusText(String(acc.state ?? 'ready')).toLowerCase() || 'ready';
    if (state === 'removed') continue;
    const credits = extractAccountResetCredits(acc, nowMs);
    if (!credits.known || !(credits.available_count > 0)) continue;
    const tierInfo = classifyExpiryTier(credits.earliest_expires_in_ms);
    if (!tierInfo) continue;

    const billing = extractAccountBillingStatus(acc);
    const label = sanitizeStatusText(String(acc.label ?? acc.account_id ?? '-')) || '-';
    const provider = sanitizeStatusText(String(acc.provider ?? 'codex')) || 'codex';
    const resettableNow = isAccountResettableNow(acc, state);
    const fiveHLeft = computeLeftPercent(acc.five_hour_used_percent);
    const weeklyLeft = computeLeftPercent(acc.weekly_used_percent);

    let advisory;
    if (billing.has_issue) {
      advisory = `resolve billing issue (${billing.status}) before resetting`;
    } else if (state === 'reauth_required') {
      advisory = `re-authenticate before resetting: pdd accounts add --provider ${provider} --label ${label}`;
    } else if (state === 'paused') {
      advisory = `unpause before resetting: pdd accounts unpause ${label}`;
    } else if (resettableNow) {
      advisory = `ready to reset now: pdd accounts reset ${label}`;
    } else {
      advisory = `use down quota before expiry, then run pdd accounts reset ${label}`;
    }

    alerts.push({
      account_id: acc.account_id ?? null,
      label,
      provider,
      tier: tierInfo.tier,
      severity: tierInfo.severity,
      available_count: credits.available_count,
      credit_id: credits.credits[0]?.id ?? null,
      expires_at: credits.earliest_expires_at,
      expires_in_ms: credits.earliest_expires_in_ms,
      expires_in: credits.earliest_expires_in,
      five_hour_left_percent: fiveHLeft,
      weekly_left_percent: weeklyLeft,
      state,
      billing_issue: billing.has_issue,
      advisory,
    });
  }

  alerts.sort((a, b) => {
    if (a.expires_in_ms !== b.expires_in_ms) return a.expires_in_ms - b.expires_in_ms;
    return a.label.localeCompare(b.label);
  });
  return alerts;
}

export function computeRecommendedNextReset(accounts, nowMs = Date.now()) {
  if (!Array.isArray(accounts) || accounts.length === 0) return null;
  const candidates = [];

  for (const acc of accounts) {
    if (!object(acc)) continue;
    const provider = sanitizeStatusText(String(acc.provider ?? 'codex')).toLowerCase() || 'codex';
    if (provider !== 'codex') continue;
    const state = sanitizeStatusText(String(acc.state ?? 'ready')).toLowerCase() || 'ready';
    if (state === 'paused' || state === 'removed' || state === 'reauth_required') continue;

    const billing = extractAccountBillingStatus(acc);
    if (billing.has_issue) continue;

    const credits = extractAccountResetCredits(acc, nowMs);
    if (!credits.known || !(credits.available_count > 0)) continue;

    const fiveHUsed = clampUsedPercent(acc.five_hour_used_percent);
    const weeklyUsed = clampUsedPercent(acc.weekly_used_percent);
    const fiveHLeft = computeLeftPercent(acc.five_hour_used_percent);
    const weeklyLeft = computeLeftPercent(acc.weekly_used_percent);
    const resettableNow = isAccountResettableNow(acc, state);
    const usedPct = Math.max(
      fiveHUsed ?? 0,
      weeklyUsed ?? 0,
      state === 'cooling' && fiveHUsed === null && weeklyUsed === null ? 100 : 0,
    );

    const expiryInMs = credits.earliest_expires_in_ms;
    const expiryHours = expiryInMs !== null ? expiryInMs / 3_600_000 : Number.POSITIVE_INFINITY;

    let expiryUrgency = 0;
    if (expiryHours <= 0.75) expiryUrgency = 100;
    else if (expiryHours <= 3) expiryUrgency = 75;
    else if (expiryHours <= 24) expiryUrgency = 50;
    else if (Number.isFinite(expiryHours)) expiryUrgency = Math.min(40, 480 / Math.max(expiryHours, 12));

    const quotaScore = usedPct * 0.6;
    const resettableBonus = resettableNow ? 35 : 0;

    let naturalResetPenalty = 0;
    if (resettableNow && expiryHours > 24) {
      const limitingResetAt = weeklyUsed !== null && weeklyUsed >= 100
        ? acc.weekly_reset_at
        : (fiveHUsed !== null && fiveHUsed >= 100 ? acc.five_hour_reset_at : acc.weekly_reset_at ?? acc.five_hour_reset_at);
      const naturalResetMs = parseTimestampMs(limitingResetAt);
      if (naturalResetMs !== null) {
        const naturalInMs = naturalResetMs - nowMs;
        if (naturalInMs > 0 && naturalInMs <= NATURAL_RESET_SOON_MS) {
          naturalResetPenalty = 25;
        }
      }
    }

    const score = Math.round((expiryUrgency + quotaScore + resettableBonus - naturalResetPenalty) * 10) / 10;
    const action = resettableNow
      ? 'reset_now'
      : (expiryHours <= 24 ? 'use_down_then_reset' : 'wait_until_exhausted');

    const label = sanitizeStatusText(String(acc.label ?? acc.account_id ?? '-')) || '-';
    const remainingMinLeft = (fiveHLeft !== null || weeklyLeft !== null)
      ? Math.min(fiveHLeft ?? 100, weeklyLeft ?? 100)
      : (state === 'cooling' ? 0 : null);
    const quotaText = remainingMinLeft !== null ? `${remainingMinLeft}% left` : `${usedPct}% used`;
    const countText = `${credits.available_count} reset${credits.available_count === 1 ? '' : 's'}`;
    const expText = credits.earliest_expires_in ? `, expires in ${credits.earliest_expires_in}` : '';

    let actionPhrase;
    if (action === 'reset_now') actionPhrase = 'exhausted and ready to reset';
    else if (action === 'use_down_then_reset') actionPhrase = 'credit expiring soon — use down quota first, then reset';
    else actionPhrase = 'use down quota before spending a reset credit';

    candidates.push({
      advisory_only: true,
      account_id: acc.account_id ?? null,
      label,
      provider: 'codex',
      action,
      score,
      available_count: credits.available_count,
      credit_id: credits.credits[0]?.id ?? null,
      expires_at: credits.earliest_expires_at,
      expires_in_ms: expiryInMs,
      expires_in: credits.earliest_expires_in,
      five_hour_left_percent: fiveHLeft,
      weekly_left_percent: weeklyLeft,
      state,
      reason: `${quotaText}, ${countText}${expText} — ${actionPhrase}`,
      command: `pdd accounts reset ${label}`,
      _usedPct: usedPct,
      _expirySort: expiryInMs ?? Number.POSITIVE_INFINITY,
    });
  }

  if (candidates.length === 0) return null;

  candidates.sort((a, b) => {
    if (b.score !== a.score) return b.score - a.score;
    if (a._expirySort !== b._expirySort) return a._expirySort - b._expirySort;
    if (b._usedPct !== a._usedPct) return b._usedPct - a._usedPct;
    return a.label.localeCompare(b.label);
  });

  const { _usedPct: _u, _expirySort: _e, ...winner } = candidates[0];
  return winner;
}

export function summarizeAccountsResetStatus(accounts, nowMs = Date.now()) {
  const list = Array.isArray(accounts) ? accounts.filter(object) : [];
  const resetAccounts = [];
  const billingIssues = [];
  let totalAvailable = 0;

  for (const acc of list) {
    const state = sanitizeStatusText(String(acc.state ?? 'ready')).toLowerCase() || 'ready';
    if (state === 'removed') continue;
    const label = sanitizeStatusText(String(acc.label ?? acc.account_id ?? '-')) || '-';
    const provider = sanitizeStatusText(String(acc.provider ?? 'codex')) || 'codex';
    const credits = extractAccountResetCredits(acc, nowMs);
    const billing = extractAccountBillingStatus(acc);

    if (billing.has_issue) {
      billingIssues.push({
        account_id: acc.account_id ?? null,
        label,
        provider,
        plan: billing.plan,
        status: billing.status,
        detail: billing.detail,
      });
    }

    if (credits.known) {
      totalAvailable += credits.available_count ?? 0;
      resetAccounts.push({
        account_id: acc.account_id ?? null,
        label,
        provider,
        state,
        plan: billing.plan,
        billing_status: billing.status,
        billing_issue: billing.has_issue,
        available_count: credits.available_count,
        earliest_expires_at: credits.earliest_expires_at,
        earliest_expires_in_ms: credits.earliest_expires_in_ms,
        earliest_expires_in: credits.earliest_expires_in,
        credits: credits.credits,
      });
    }
  }

  resetAccounts.sort((a, b) => {
    const aExp = a.earliest_expires_in_ms ?? Number.POSITIVE_INFINITY;
    const bExp = b.earliest_expires_in_ms ?? Number.POSITIVE_INFINITY;
    if (aExp !== bExp) return aExp - bExp;
    return a.label.localeCompare(b.label);
  });

  const expiryAlerts = evaluateResetExpiryAlerts(list, nowMs);
  const recommendedNextReset = computeRecommendedNextReset(list, nowMs);

  return {
    has_any_reset_data: resetAccounts.length > 0 || recommendedNextReset !== null,
    reset_credits: {
      total_available: totalAvailable,
      accounts: resetAccounts,
    },
    billing_issues: billingIssues,
    expiry_alerts: expiryAlerts,
    recommended_next_reset: recommendedNextReset,
  };
}

export function formatResetCreditCountdown(credits) {
  if (!credits || !credits.known) return '';
  const count = credits.available_count ?? 0;
  const countLabel = `${count} left`;
  if (count <= 0 || !credits.earliest_expires_at) return countLabel;
  const utc = formatUtcTimestamp(credits.earliest_expires_at);
  const inText = credits.earliest_expires_in;
  if (inText && utc) return `${countLabel} (earliest expires in ${inText}, ${utc})`;
  if (inText) return `${countLabel} (earliest expires in ${inText})`;
  return utc ? `${countLabel} (earliest expires ${utc})` : countLabel;
}

export function formatBillingStatusLine(billing) {
  if (!billing || !billing.known) return '';
  const statusPart = billing.status || 'issue';
  const planPart = billing.plan ? ` (${billing.plan})` : '';
  const detailPart = billing.detail ? ` — ${billing.detail}` : '';
  return `${statusPart}${planPart}${detailPart}`;
}
