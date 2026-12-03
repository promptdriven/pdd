// Prompt: prompts/cli/metrics-model.prompt.md

export const METRICS_SCHEMA = 'pdd.metrics.v1';

const HOUR_MS = 3_600_000;
const MAX_DATE_MS = 8_640_000_000_000_000;
const MAX_DAILY_BUCKETS = 366;
const MAX_WEEKLY_BUCKETS = 54;
const DAY_START_RE = /^([01]\d|2[0-3]):([0-5]\d)$/;
const WINDOW_RE = /^(today|yesterday|([1-9]\d{0,3})([hdw]))$/i;
const POS_INT_RE = /^\d+$/;
const ISO_DATE_RE = /^(\d{4})-(\d{2})-(\d{2})$/;
const ISO_TS_RE = /^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}(?::\d{2}(?:\.\d{1,9})?)?(?:Z|[+-]\d{2}:\d{2})$/i;
const AP_BRANCH_RE = /^pdd\/(?:[^/]+\/)?issue-\d+(?:[-/].*)?$/i;
const AP_BREAK_IT_RE = /^- \*\*Break-It:\*\*/m;
const AP_REVIEW_RE = /^- \*\*Blind Review:\*\*/m;
const GIT_REVERT_RE = /\bThis reverts (?:merge )?commit ([0-9a-f]{7,40})\b/gi;
const GH_REVERT_RE = /^Revert\s+(?:"[^"\r\n]*\(#(\d+)\)"|'[^'\r\n]*\(#(\d+)\)'|[^\r\n]*?\(#(\d+)\))/i;
const HEX_SHA_RE = /^[0-9a-f]{7,40}$/i;
const FAILED_RUNS = new Set(['failed', 'land-failed', 'land-verify-failed']);
const OUT_OF_SCOPE_RUNS = new Set(['out-of-scope', 'out_of_scope']);
const SKIP_RUNS = new Set(['idle', 'skipped']);
const WEEKDAYS = ['Sun', 'Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat'];
const MONTHS = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];
const SHORT_TZ_LABELS = Object.freeze({
  UTC: 'UTC', 'Etc/UTC': 'UTC', 'Etc/GMT': 'UTC', GMT: 'UTC',
  'America/Los_Angeles': 'PT', 'US/Pacific': 'PT',
  'America/Denver': 'MT', 'US/Mountain': 'MT',
  'America/Chicago': 'CT', 'US/Central': 'CT',
  'America/New_York': 'ET', 'US/Eastern': 'ET',
});

export class MetricsInputError extends Error {
  constructor(message, code = 'invalid_metrics_input') {
    super(message);
    this.name = 'MetricsInputError';
    this.code = code;
    this.exitCode = 2;
  }
}

const hasCtrl = s => [...s].some(ch => { const c = ch.charCodeAt(0); return c < 0x20 || c === 0x7f; });
const posInt = v => Number.isSafeInteger(v) && v > 0;
const round1 = n => Math.round(n * 10) / 10;
const pad2 = n => String(n).padStart(2, '0');
const parseMs = v => {
  const ms = typeof v === 'number' ? v : (typeof v === 'string' && v.trim() ? Date.parse(v) : Number.NaN);
  return Number.isFinite(ms) && Math.abs(ms) <= MAX_DATE_MS ? ms : Number.NaN;
};
const normSha = v => (typeof v === 'string' && HEX_SHA_RE.test(v.trim()) ? v.trim().toLowerCase() : null);
const sameShaPrefix = (a, b) => Boolean(a && b && (a.startsWith(b) || b.startsWith(a)));

export function validateTimezone(tz) {
  if (typeof tz !== 'string' || !tz.trim() || hasCtrl(tz)) {
    throw new MetricsInputError(`Invalid timezone "${tz ?? ''}". Use an IANA name like America/Los_Angeles or UTC.`, 'invalid_timezone');
  }
  const clean = tz.trim();
  try { new Intl.DateTimeFormat('en-US', { timeZone: clean }).format(new Date(0)); }
  catch { throw new MetricsInputError(`Unknown timezone "${clean}". Use an IANA name like America/Los_Angeles or UTC.`, 'invalid_timezone'); }
  return clean;
}

export function parseDayStart(value) {
  if (typeof value !== 'string' || !DAY_START_RE.test(value.trim())) {
    throw new MetricsInputError(`Invalid --day-start "${value ?? ''}". Use 24-hour HH:MM (for example 09:00).`, 'invalid_day_start');
  }
  const [, hh, mm] = DAY_START_RE.exec(value.trim());
  return { hour: Number(hh), minute: Number(mm), text: `${hh}:${mm}` };
}

export function parsePositiveIntOption(value, flagName, min, max, code = 'invalid_metrics_input') {
  let n = Number.NaN;
  if (typeof value === 'number' && Number.isSafeInteger(value)) n = value;
  else if (typeof value === 'string' && POS_INT_RE.test(value.trim())) n = Number(value.trim());
  if (!Number.isSafeInteger(n) || n < min || n > max) {
    throw new MetricsInputError(`Invalid ${flagName} "${value ?? ''}". Use an integer between ${min} and ${max}.`, code);
  }
  return n;
}

export function parseGroupBy(value) {
  const clean = typeof value === 'string' ? value.trim().toLowerCase() : '';
  if (clean === 'day' || clean === 'week') return clean;
  throw new MetricsInputError(`Invalid --by "${value ?? ''}". Use day or week.`, 'invalid_group_by');
}

export function parseScope(value) {
  const clean = typeof value === 'string' ? value.trim().toLowerCase() : '';
  if (clean === 'autopilot' || clean === 'all') return clean;
  throw new MetricsInputError(`Invalid --scope "${value ?? ''}". Use autopilot or all.`, 'invalid_scope');
}

export function formatDayBoundaryLabel(dayStart) {
  const ds = typeof dayStart === 'string' ? parseDayStart(dayStart) : dayStart;
  if (ds.minute !== 0 || ds.hour === 0) return `${ds.text}-${ds.text}`;
  const tag = ds.hour < 12 ? `${ds.hour}am` : (ds.hour === 12 ? '12pm' : `${ds.hour - 12}pm`);
  return `${tag}-${tag}`;
}

export function shortTimezoneLabel(tz) {
  const clean = String(tz ?? '').trim();
  return Object.hasOwn(SHORT_TZ_LABELS, clean) ? SHORT_TZ_LABELS[clean] : clean;
}

const DTF_PARTS_CACHE = new Map();
function cachedPartsDtf(tz) {
  let dtf = DTF_PARTS_CACHE.get(tz);
  if (!dtf) {
    dtf = new Intl.DateTimeFormat('en-CA', {
      timeZone: tz, year: 'numeric', month: '2-digit', day: '2-digit',
      hour: '2-digit', minute: '2-digit', second: '2-digit', hourCycle: 'h23',
    });
    if (DTF_PARTS_CACHE.size >= 64) DTF_PARTS_CACHE.clear();
    DTF_PARTS_CACHE.set(tz, dtf);
  }
  return dtf;
}

function localParts(utcMs, timeZone) {
  const parts = cachedPartsDtf(timeZone).formatToParts(new Date(utcMs));
  const m = Object.create(null);
  for (const p of parts) if (p.type !== 'literal') m[p.type] = Number(p.value);
  return { year: m.year, month: m.month, day: m.day, hour: m.hour === 24 ? 0 : m.hour, minute: m.minute, second: m.second };
}

function tzOffsetMs(utcMs, timeZone) {
  const wholeSec = Math.floor(utcMs / 1000) * 1000;
  const p = localParts(wholeSec, timeZone);
  return Date.UTC(p.year, p.month - 1, p.day, p.hour, p.minute, p.second) - wholeSec;
}

export function localWallToUtcMs(year, month, day, hour, minute, timeZone) {
  const target = Date.UTC(year, month - 1, day, hour, minute, 0, 0);
  const c1 = target - tzOffsetMs(target, timeZone);
  const c2 = target - tzOffsetMs(c1, timeZone);
  const c3 = target - tzOffsetMs(c2, timeZone);
  const wallAsUtc = ms => { const p = localParts(ms, timeZone); return Date.UTC(p.year, p.month - 1, p.day, p.hour, p.minute, 0, 0); };
  if (wallAsUtc(c3) === target) {
    for (const shift of [HOUR_MS, HOUR_MS / 2]) if (wallAsUtc(c3 - shift) === target) return c3 - shift;
    return c3;
  }
  let lo = Math.floor((c3 - 3 * HOUR_MS) / 60_000), hi = Math.ceil((c3 + 3 * HOUR_MS) / 60_000);
  while (lo < hi) {
    const mid = Math.floor((lo + hi) / 2);
    if (wallAsUtc(mid * 60_000) >= target) hi = mid;
    else lo = mid + 1;
  }
  return lo * 60_000;
}

const shiftCal = (y, m, d, delta) => { const dt = new Date(Date.UTC(y, m - 1, d + delta)); return { year: dt.getUTCFullYear(), month: dt.getUTCMonth() + 1, day: dt.getUTCDate() }; };
const isoDateOf = (y, m, d) => `${String(y).padStart(4, '0')}-${pad2(m)}-${pad2(d)}`;
const fmtLocal = (ms, tz) => { const p = localParts(ms, tz); return `${isoDateOf(p.year, p.month, p.day)} ${pad2(p.hour)}:${pad2(p.minute)}`; };
const calWeekday = (y, m, d) => new Date(Date.UTC(y, m - 1, d)).getUTCDay();
const fmtDayLabelFromCal = ({ year, month, day }) => `${WEEKDAYS[calWeekday(year, month, day)]} ${MONTHS[month - 1]} ${day}`;
const fmtHeaderDate = (ms, tz) => { const p = localParts(ms, tz); return `${WEEKDAYS[calWeekday(p.year, p.month, p.day)]}, ${MONTHS[p.month - 1]} ${p.day}`; };
const fmtWeekLabel = (mon, sun) => (mon.month === sun.month
  ? `${MONTHS[mon.month - 1]} ${mon.day}-${sun.day}`
  : `${MONTHS[mon.month - 1]} ${mon.day}-${MONTHS[sun.month - 1]} ${sun.day}`);

export function bucketDayForMs(utcMs, timeZone, dayStart) {
  const ds = typeof dayStart === 'string' ? parseDayStart(dayStart) : dayStart;
  const p = localParts(utcMs, timeZone);
  const cal = (p.hour * 60 + p.minute) < (ds.hour * 60 + ds.minute) ? shiftCal(p.year, p.month, p.day, -1) : { year: p.year, month: p.month, day: p.day };
  return { ...cal, isoDate: isoDateOf(cal.year, cal.month, cal.day) };
}

export function weekStartForBucketDay(bucketDay) {
  const monOffset = (calWeekday(bucketDay.year, bucketDay.month, bucketDay.day) + 6) % 7;
  const mon = shiftCal(bucketDay.year, bucketDay.month, bucketDay.day, -monOffset);
  return { ...mon, isoDate: isoDateOf(mon.year, mon.month, mon.day) };
}

function parseBound(raw, flagName, tz, ds) {
  if (typeof raw !== 'string' || !raw.trim() || hasCtrl(raw)) {
    throw new MetricsInputError(`Invalid ${flagName} "${raw ?? ''}". Use ISO-8601 (with Z or offset) or YYYY-MM-DD.`, 'invalid_bound');
  }
  const text = raw.trim(), dm = ISO_DATE_RE.exec(text);
  if (dm) {
    const [y, m, d] = [Number(dm[1]), Number(dm[2]), Number(dm[3])], probe = new Date(Date.UTC(y, m - 1, d));
    if (probe.getUTCFullYear() !== y || probe.getUTCMonth() !== m - 1 || probe.getUTCDate() !== d) {
      throw new MetricsInputError(`Invalid calendar date "${text}" for ${flagName}.`, 'invalid_bound');
    }
    return localWallToUtcMs(y, m, d, ds.hour, ds.minute, tz);
  }
  if (!ISO_TS_RE.test(text)) throw new MetricsInputError(`Invalid ${flagName} "${text}". Include timezone (Z or +/-HH:MM) or use YYYY-MM-DD.`, 'invalid_bound');
  const ms = Date.parse(text);
  if (!Number.isFinite(ms)) throw new MetricsInputError(`Invalid timestamp "${text}" for ${flagName}.`, 'invalid_bound');
  return ms;
}

export function resolveTimeWindow({ nowMs = Date.now(), tz = 'UTC', dayStart = '00:00', window, days, weeks, groupBy, since, until } = {}) {
  if (!Number.isFinite(nowMs) || Math.abs(nowMs) > MAX_DATE_MS) throw new MetricsInputError('Invalid reference clock timestamp.', 'invalid_time');
  const timezone = validateTimezone(tz), ds = parseDayStart(dayStart);
  const explicitGroupBy = groupBy != null && String(groupBy).trim() !== '' ? parseGroupBy(String(groupBy)) : null;
  const hasSince = since != null && String(since).trim() !== '', hasUntil = until != null && String(until).trim() !== '';
  const hasWindow = window != null && String(window).trim() !== '';
  const hasDays = days != null && String(days).trim() !== '';
  const hasWeeks = weeks != null && String(weeks).trim() !== '';
  const hasBounds = hasSince || hasUntil;

  if ([hasWindow, hasDays, hasWeeks, hasBounds].filter(Boolean).length > 1) {
    throw new MetricsInputError('Choose only one of --window, --days, --weeks, or --since/--until.', 'conflicting_window');
  }
  if (hasUntil && !hasSince) throw new MetricsInputError('Option --until requires --since.', 'missing_since');

  let sinceMs, untilMs, label, inclusiveEnd = true, resolvedGroupBy = explicitGroupBy ?? 'day';
  if (hasSince) {
    sinceMs = parseBound(String(since), '--since', timezone, ds);
    untilMs = hasUntil ? parseBound(String(until), '--until', timezone, ds) : nowMs;
    if (sinceMs >= untilMs) throw new MetricsInputError('Window start (--since) must be earlier than end (--until).', 'invalid_window_range');
    inclusiveEnd = !hasUntil;
    label = 'custom';
  } else if (hasDays) {
    const n = parsePositiveIntOption(days, '--days', 1, 365, 'invalid_days');
    const d0 = bucketDayForMs(nowMs, timezone, ds), first = shiftCal(d0.year, d0.month, d0.day, -(n - 1));
    sinceMs = localWallToUtcMs(first.year, first.month, first.day, ds.hour, ds.minute, timezone);
    untilMs = nowMs;
    label = `${n}d`;
  } else if (hasWeeks) {
    const n = parsePositiveIntOption(weeks, '--weeks', 1, 52, 'invalid_weeks');
    const curMon = weekStartForBucketDay(bucketDayForMs(nowMs, timezone, ds));
    const firstMon = shiftCal(curMon.year, curMon.month, curMon.day, -(n - 1) * 7);
    sinceMs = localWallToUtcMs(firstMon.year, firstMon.month, firstMon.day, ds.hour, ds.minute, timezone);
    untilMs = nowMs;
    label = `${n}w`;
    resolvedGroupBy = explicitGroupBy ?? 'week';
  } else {
    const spec = hasWindow ? String(window).trim() : (explicitGroupBy === 'week' ? '4w' : '7d');
    const wm = WINDOW_RE.exec(spec);
    if (!wm) throw new MetricsInputError(`Invalid --window "${spec}". Use today, yesterday, <N>h (e.g. 24h), <N>d (e.g. 7d), or <N>w (e.g. 4w).`, 'invalid_window');
    const lower = wm[1].toLowerCase();
    if (lower === 'today' || lower === 'yesterday') {
      const d0 = bucketDayForMs(nowMs, timezone, ds), d0Ms = localWallToUtcMs(d0.year, d0.month, d0.day, ds.hour, ds.minute, timezone);
      if (lower === 'today') { sinceMs = d0Ms; untilMs = nowMs; }
      else { const prev = shiftCal(d0.year, d0.month, d0.day, -1); sinceMs = localWallToUtcMs(prev.year, prev.month, prev.day, ds.hour, ds.minute, timezone); untilMs = d0Ms; inclusiveEnd = false; }
      label = lower;
    } else {
      const n = Number(wm[2]), unit = wm[3].toLowerCase();
      if (unit === 'h') {
        if (n < 1 || n > 8760) throw new MetricsInputError('Hour window must be between 1h and 8760h.', 'invalid_window');
        sinceMs = nowMs - n * HOUR_MS; untilMs = nowMs; label = `${n}h`;
      } else if (unit === 'd') {
        if (n < 1 || n > 365) throw new MetricsInputError('Day window must be between 1d and 365d.', 'invalid_window');
        const d0 = bucketDayForMs(nowMs, timezone, ds), first = shiftCal(d0.year, d0.month, d0.day, -(n - 1));
        sinceMs = localWallToUtcMs(first.year, first.month, first.day, ds.hour, ds.minute, timezone); untilMs = nowMs; label = `${n}d`;
      } else {
        if (n < 1 || n > 52) throw new MetricsInputError('Week window must be between 1w and 52w.', 'invalid_window');
        const curMon = weekStartForBucketDay(bucketDayForMs(nowMs, timezone, ds));
        const firstMon = shiftCal(curMon.year, curMon.month, curMon.day, -(n - 1) * 7);
        sinceMs = localWallToUtcMs(firstMon.year, firstMon.month, firstMon.day, ds.hour, ds.minute, timezone); untilMs = nowMs; label = `${n}w`;
        resolvedGroupBy = explicitGroupBy ?? 'week';
      }
    }
  }

  const firstDay = bucketDayForMs(sinceMs, timezone, ds);
  const lastDay = bucketDayForMs(inclusiveEnd ? untilMs : Math.max(sinceMs, untilMs - 1), timezone, ds);
  const buckets = [];
  let cur = firstDay;
  for (let i = 0; i < MAX_DAILY_BUCKETS; i += 1) {
    const startMs = localWallToUtcMs(cur.year, cur.month, cur.day, ds.hour, ds.minute, timezone);
    const next = shiftCal(cur.year, cur.month, cur.day, 1);
    const endMs = localWallToUtcMs(next.year, next.month, next.day, ds.hour, ds.minute, timezone);
    buckets.push({ isoDate: cur.isoDate, endIsoDate: cur.isoDate, label: fmtDayLabelFromCal(cur), startIso: new Date(startMs).toISOString(), endIso: new Date(endMs).toISOString(), startMs, endMs });
    if (cur.isoDate === lastDay.isoDate) break;
    cur = { ...next, isoDate: isoDateOf(next.year, next.month, next.day) };
  }

  const weekBuckets = [];
  if (resolvedGroupBy === 'week') {
    const firstMon = weekStartForBucketDay(firstDay), lastMon = weekStartForBucketDay(lastDay);
    let mon = firstMon;
    for (let i = 0; i < MAX_WEEKLY_BUCKETS; i += 1) {
      const sun = shiftCal(mon.year, mon.month, mon.day, 6);
      const nextMon = shiftCal(mon.year, mon.month, mon.day, 7);
      const startMs = localWallToUtcMs(mon.year, mon.month, mon.day, ds.hour, ds.minute, timezone);
      const endMs = localWallToUtcMs(nextMon.year, nextMon.month, nextMon.day, ds.hour, ds.minute, timezone);
      weekBuckets.push({
        isoDate: mon.isoDate, endIsoDate: isoDateOf(sun.year, sun.month, sun.day), label: fmtWeekLabel(mon, sun),
        startIso: new Date(startMs).toISOString(), endIso: new Date(endMs).toISOString(), startMs, endMs,
      });
      if (mon.isoDate === lastMon.isoDate) break;
      mon = { ...nextMon, isoDate: isoDateOf(nextMon.year, nextMon.month, nextMon.day) };
    }
  }

  return {
    label, groupBy: resolvedGroupBy, timezone, timezoneLabel: shortTimezoneLabel(timezone),
    dayStart: ds.text, dayBoundaryLabel: formatDayBoundaryLabel(ds),
    sinceMs, untilMs, inclusiveEnd, buckets, weekBuckets,
    sinceIso: new Date(sinceMs).toISOString(), untilIso: new Date(untilMs).toISOString(),
    sinceLocal: fmtLocal(sinceMs, timezone), untilLocal: fmtLocal(untilMs, timezone),
  };
}

export function isAutopilotPr(pr, { ledgerPrNumbers = new Set(), autopilotLabel = 'pdd:autopilot' } = {}) {
  const signals = [];
  if (posInt(pr?.number) && ledgerPrNumbers.has(pr.number)) signals.push('ledger');
  if (AP_BRANCH_RE.test(String(pr?.headRef ?? pr?.headRefName ?? pr?.head?.ref ?? ''))) signals.push('branch');
  const body = String(pr?.body ?? '');
  if (AP_BREAK_IT_RE.test(body) && AP_REVIEW_RE.test(body)) signals.push('body');
  const lbl = String(autopilotLabel || 'pdd:autopilot').toLowerCase();
  const labels = Array.isArray(pr?.labels) ? pr.labels : (Array.isArray(pr?.labels?.nodes) ? pr.labels.nodes : []);
  if (labels.some(l => String(typeof l === 'string' ? l : l?.name ?? '').toLowerCase() === lbl)) signals.push('label');
  return { match: signals.length > 0, signals };
}

function buildRevertSets(commits, ledgerEntries) {
  const revertedShas = new Set(), revertedPrs = new Set();
  for (const c of Array.isArray(commits) ? commits : []) {
    const msg = String(c?.message ?? c?.commit?.message ?? '');
    if (!msg) continue;
    GIT_REVERT_RE.lastIndex = 0;
    for (let m = GIT_REVERT_RE.exec(msg); m !== null; m = GIT_REVERT_RE.exec(msg)) revertedShas.add(m[1].toLowerCase());
    const hm = GH_REVERT_RE.exec(msg.split(/\r?\n/, 1)[0].trim()), n = hm ? Number(hm[1] || hm[2] || hm[3]) : Number.NaN;
    if (posInt(n)) revertedPrs.add(n);
  }
  for (const e of Array.isArray(ledgerEntries) ? ledgerEntries : []) {
    if (e?.event !== 'investigate' || e?.tripped !== true || !e.evidence || typeof e.evidence !== 'object') continue;
    for (const k of ['revertedPrNumber', 'prNumber']) if (posInt(e.evidence[k])) revertedPrs.add(e.evidence[k]);
    for (const k of ['revertedSha', 'headSha']) { const s = normSha(e.evidence[k]); if (s) revertedShas.add(s); }
  }
  return { revertedShas: [...revertedShas], revertedPrs };
}

function hasClosingIssueReopenedAfter(rawPr, mergedMs) {
  if (!Number.isFinite(mergedMs)) return false;
  const refs = Array.isArray(rawPr?.closingIssuesReferences)
    ? rawPr.closingIssuesReferences
    : (Array.isArray(rawPr?.closingIssuesReferences?.nodes) ? rawPr.closingIssuesReferences.nodes : []);
  for (const iss of refs) {
    if (!iss || typeof iss !== 'object') continue;
    const direct = parseMs(iss.reopenedAt);
    if (Number.isFinite(direct) && direct > mergedMs) return true;
    const items = Array.isArray(iss.reopenedEvents)
      ? iss.reopenedEvents
      : (Array.isArray(iss.timelineItems?.nodes) ? iss.timelineItems.nodes : []);
    for (const ev of items) {
      const ts = parseMs(typeof ev === 'string' ? ev : (ev?.createdAt ?? ev?.at));
      if (Number.isFinite(ts) && ts > mergedMs) return true;
    }
  }
  return false;
}

function normalizeRepoIssues(rawIssues) {
  if (!Array.isArray(rawIssues)) return null;
  const byNum = new Map();
  for (const raw of rawIssues) {
    const number = raw?.number;
    const createdMs = parseMs(raw?.createdAt ?? raw?.created_at);
    if (!posInt(number) || !Number.isFinite(createdMs)) continue;
    const closedMs = parseMs(raw?.closedAt ?? raw?.closed_at);
    const isOpen = String(raw?.state ?? '').toUpperCase() === 'OPEN';
    byNum.set(number, { number, createdMs, closedMs, isOpen });
  }
  return [...byNum.values()];
}

function countIssuesInInterval(issues, startMs, endMs) {
  if (!Array.isArray(issues)) return null;
  const effEnd = Math.max(startMs + 1, endMs);
  let n = 0;
  for (const iss of issues) {
    if (iss.createdMs < effEnd && (iss.isOpen || !Number.isFinite(iss.closedMs) || iss.closedMs >= startMs)) n += 1;
  }
  return n;
}

const emptyCounts = () => ({ opened: 0, merged: 0, open: 0, closedUnmerged: 0, reverted: 0, mergedInWindow: 0 });
const emptyRuns = () => ({ total: 0, prOpened: 0, alreadyFixed: 0, needsPerson: 0, verifyHold: 0, repairExhausted: 0, failed: 0, outOfScope: 0, other: 0 });

const finalizeRuns = r => {
  const eligible = r.total - r.outOfScope;
  return {
    total: r.total, eligible, prOpened: r.prOpened, alreadyFixed: r.alreadyFixed,
    needsPerson: r.needsPerson, verifyHold: r.verifyHold, repairExhausted: r.repairExhausted,
    failed: r.failed, outOfScope: r.outOfScope, other: r.other,
    prRateEligiblePct: eligible > 0 ? round1((r.prOpened / eligible) * 100) : null,
  };
};

function finalizeCounts(c, r = emptyRuns(), pool = null) {
  const decided = c.merged + c.closedUnmerged;
  const eligible = r.total - r.outOfScope;
  const nonPrEligible = Math.max(0, eligible - r.prOpened);
  const taken = Math.max(c.opened, r.prOpened) + nonPrEligible;
  return {
    pool, taken, opened: c.opened, merged: c.merged, open: c.open, inReview: c.open,
    closedUnmerged: c.closedUnmerged, decided, reverted: c.reverted, regressions: c.reverted,
    cleanMerged: c.merged - c.reverted, mergedInWindow: c.mergedInWindow, outOfScope: r.outOfScope,
    takenPctOfPool: pool !== null && pool > 0 ? round1((taken / pool) * 100) : null,
    prRateTakenPct: taken > 0 ? round1((c.opened / taken) * 100) : null,
    mergeRateTakenPct: taken > 0 ? round1((c.merged / taken) * 100) : null,
    mergeRateDecidedPct: decided > 0 ? round1((c.merged / decided) * 100) : null,
    mergeRateOpenedPct: c.opened > 0 ? round1((c.merged / c.opened) * 100) : null,
    regressionRatePct: c.merged > 0 ? round1((c.reverted / c.merged) * 100) : null,
  };
}

export function classifyLedgerRun(e) {
  if (!e || typeof e !== 'object' || e.event !== 'tick') return null;
  const raw = typeof e.status === 'string' && e.status.trim() ? e.status : (typeof e.outcome === 'string' ? e.outcome : '');
  const st = raw.trim().toLowerCase();
  if (SKIP_RUNS.has(st)) return null;
  if (posInt(e.prNumber) && e.stage !== 'land') return 'prOpened';
  if (OUT_OF_SCOPE_RUNS.has(st)) return 'outOfScope';
  if (st === 'already-fixed') return 'alreadyFixed';
  if (st === 'needs-person') return 'needsPerson';
  if (st === 'review-before-exec-hold') return 'verifyHold';
  if (st === 'repair-exhausted') return 'repairExhausted';
  return FAILED_RUNS.has(st) ? 'failed' : 'other';
}

function webPrUrl(raw, repo, number) {
  for (const cand of [raw?.html_url, raw?.url]) {
    if (typeof cand !== 'string') continue;
    try {
      const u = new URL(cand);
      if (u.protocol === 'https:' && u.hostname === 'github.com') return cand;
    } catch {}
  }
  return `https://github.com/${repo}/pull/${number}`;
}

export function calculateMetricsReport({ repos = [], windowSpec, nowMs = Date.now(), scope = 'autopilot' } = {}) {
  const normScope = parseScope(scope);
  const inWin = ms => Number.isFinite(ms) && ms >= windowSpec.sinceMs && (windowSpec.inclusiveEnd ? ms <= windowSpec.untilMs : ms < windowSpec.untilMs);
  const totals = emptyCounts(), runs = emptyRuns(), byRepo = [], prs = [], warnings = [];
  const dailyMap = new Map(windowSpec.buckets.map(b => [b.isoDate, { ...b, counts: emptyCounts(), runs: emptyRuns(), pool: 0, poolKnown: false }]));
  const useWeeks = windowSpec.groupBy === 'week' && Array.isArray(windowSpec.weekBuckets) && windowSpec.weekBuckets.length > 0;
  const weekMap = useWeeks
    ? new Map(windowSpec.weekBuckets.map(b => [b.isoDate, { ...b, counts: emptyCounts(), runs: emptyRuns(), pool: 0, poolKnown: false }]))
    : null;
  const bucketInterval = b => {
    const startMs = Math.max(b.startMs, windowSpec.sinceMs);
    const rawEnd = Math.min(b.endMs, windowSpec.untilMs);
    const endMs = windowSpec.inclusiveEnd && rawEnd === windowSpec.untilMs ? rawEnd + 1 : rawEnd;
    return [startMs, endMs];
  };
  const totalEndMs = windowSpec.inclusiveEnd ? windowSpec.untilMs + 1 : windowSpec.untilMs;

  let openIssuesTotal = 0, openIssuesKnown = false, totalPool = 0, totalPoolKnown = false;
  let anyLedger = false, ghLive = 0, ghOffline = 0;

  for (const r of repos) {
    const rc = emptyCounts(), rr = emptyRuns(), ledger = Array.isArray(r.ledgerEntries) ? r.ledgerEntries : [], ledgerPrs = new Set();
    const normIssues = normalizeRepoIssues(r.issues);
    const repoPool = normIssues !== null ? countIssuesInInterval(normIssues, windowSpec.sinceMs, totalEndMs) : null;
    if (repoPool !== null) {
      totalPool += repoPool;
      totalPoolKnown = true;
      for (const row of dailyMap.values()) {
        const [bs, be] = bucketInterval(row);
        row.pool += countIssuesInInterval(normIssues, bs, be);
        row.poolKnown = true;
      }
      if (weekMap) {
        for (const row of weekMap.values()) {
          const [bs, be] = bucketInterval(row);
          row.pool += countIssuesInInterval(normIssues, bs, be);
          row.poolKnown = true;
        }
      }
    }

    for (const e of ledger) {
      if (e?.event === 'tick' && posInt(e.prNumber)) ledgerPrs.add(e.prNumber);
      const atMs = parseMs(e?.at);
      const b = inWin(atMs) ? classifyLedgerRun(e) : null;
      if (b) {
        rr[b] += 1; rr.total += 1; runs[b] += 1; runs.total += 1;
        const bDay = bucketDayForMs(atMs, windowSpec.timezone, windowSpec.dayStart);
        const dRow = dailyMap.get(bDay.isoDate);
        if (dRow) { dRow.runs[b] += 1; dRow.runs.total += 1; }
        if (weekMap) {
          const wRow = weekMap.get(weekStartForBucketDay(bDay).isoDate);
          if (wRow) { wRow.runs[b] += 1; wRow.runs.total += 1; }
        }
      }
    }
    if (r.ledgerAvailable) anyLedger = true;
    if (r.githubStatus === 'live') ghLive += 1; else if (r.githubStatus === 'offline') ghOffline += 1;
    if (r.warning) warnings.push(`${r.repo}: ${r.warning}`);
    if (Number.isSafeInteger(r.openIssues) && r.openIssues >= 0) { openIssuesTotal += r.openIssues; openIssuesKnown = true; }

    const { revertedShas, revertedPrs } = buildRevertSets(r.commits, ledger), seen = new Set();
    for (const raw of Array.isArray(r.prs) ? r.prs : []) {
      const number = raw?.number;
      if (!posInt(number) || seen.has(number)) continue;
      seen.add(number);
      const det = isAutopilotPr(raw, { ledgerPrNumbers: ledgerPrs, autopilotLabel: r.autopilotLabel });
      if (normScope === 'autopilot' && !det.match) continue;
      const detectedBy = det.match ? det.signals : ['all'];
      const createdMs = parseMs(raw.createdAt ?? raw.created_at), mergedMs = parseMs(raw.mergedAt ?? raw.merged_at), closedMs = parseMs(raw.closedAt ?? raw.closed_at);
      const state = Number.isFinite(mergedMs) || String(raw.state ?? '').toUpperCase() === 'MERGED' ? 'merged' : (String(raw.state ?? '').toLowerCase() === 'open' ? 'open' : 'closed');
      if (state === 'merged' && inWin(mergedMs)) {
        rc.mergedInWindow += 1;
        totals.mergedInWindow += 1;
        const mDay = bucketDayForMs(mergedMs, windowSpec.timezone, windowSpec.dayStart);
        const mRow = dailyMap.get(mDay.isoDate);
        if (mRow) mRow.counts.mergedInWindow += 1;
        if (weekMap) {
          const mwRow = weekMap.get(weekStartForBucketDay(mDay).isoDate);
          if (mwRow) mwRow.counts.mergedInWindow += 1;
        }
      }
      if (!inWin(createdMs)) continue;
      const mergeSha = normSha(raw.mergeCommitSha ?? raw.merge_commit_sha ?? raw.mergeCommit?.oid);
      const byRevert = state === 'merged' && (revertedPrs.has(number) || (mergeSha !== null && revertedShas.some(s => sameShaPrefix(s, mergeSha))));
      const byReopen = state === 'merged' && hasClosingIssueReopenedAfter(raw, mergedMs);
      const reverted = byRevert || byReopen;
      const bDay = bucketDayForMs(createdMs, windowSpec.timezone, windowSpec.dayStart);
      const dayRow = dailyMap.get(bDay.isoDate);
      const weekRow = weekMap ? weekMap.get(weekStartForBucketDay(bDay).isoDate) : null;
      for (const acc of [rc, totals, ...(dayRow ? [dayRow.counts] : []), ...(weekRow ? [weekRow.counts] : [])]) {
        acc.opened += 1;
        if (state === 'merged') acc.merged += 1; else if (state === 'open') acc.open += 1; else acc.closedUnmerged += 1;
        if (reverted) acc.reverted += 1;
      }
      prs.push({
        repo: r.repo, number, title: String(raw.title ?? '').replace(/\s+/g, ' ').trim(), state, reverted,
        url: webPrUrl(raw, r.repo, number), headRef: String(raw.headRef ?? raw.headRefName ?? raw.head?.ref ?? ''),
        createdAt: new Date(createdMs).toISOString(), mergedAt: Number.isFinite(mergedMs) ? new Date(mergedMs).toISOString() : null,
        closedAt: Number.isFinite(closedMs) ? new Date(closedMs).toISOString() : null, day: bDay.isoDate, detectedBy,
      });
    }
    byRepo.push({
      repo: r.repo, openIssues: Number.isSafeInteger(r.openIssues) && r.openIssues >= 0 ? r.openIssues : null,
      ledgerAvailable: Boolean(r.ledgerAvailable), githubStatus: r.githubStatus ?? 'live',
      ...finalizeCounts(rc, rr, repoPool), runs: finalizeRuns(rr),
    });
  }

  prs.sort((a, b) => (b.createdAt < a.createdAt ? -1 : b.createdAt > a.createdAt ? 1 : b.number - a.number));
  const toRow = b => ({
    isoDate: b.isoDate, endIsoDate: b.endIsoDate, label: b.label, startIso: b.startIso, endIso: b.endIso,
    ...finalizeCounts(b.counts, b.runs, b.poolKnown ? b.pool : null),
  });
  const daily = [...dailyMap.values()].map(toRow);
  const windows = weekMap ? [...weekMap.values()].map(toRow) : daily;
  const githubSummary = repos.length > 0 && ghLive === repos.length ? 'live' : (repos.length > 0 && ghOffline === repos.length ? 'offline' : (ghLive > 0 ? 'partial' : 'unavailable'));

  return {
    schema: METRICS_SCHEMA, generatedAt: new Date(nowMs).toISOString(), repos: repos.map(r => r.repo), scope: normScope,
    window: {
      label: windowSpec.label, groupBy: windowSpec.groupBy ?? 'day',
      timezone: windowSpec.timezone, timezoneLabel: windowSpec.timezoneLabel ?? shortTimezoneLabel(windowSpec.timezone),
      dayStart: windowSpec.dayStart, dayBoundaryLabel: windowSpec.dayBoundaryLabel ?? formatDayBoundaryLabel(windowSpec.dayStart),
      sinceIso: windowSpec.sinceIso, untilIso: windowSpec.untilIso, sinceLocal: windowSpec.sinceLocal, untilLocal: windowSpec.untilLocal,
    },
    openIssues: openIssuesKnown ? openIssuesTotal : null,
    totals: finalizeCounts(totals, runs, totalPoolKnown ? totalPool : null),
    byRepo, windows, daily,
    runs: { ledgerAvailable: anyLedger, ...finalizeRuns(runs) }, prs,
    sources: { github: githubSummary, ledger: anyLedger ? 'present' : 'absent', warnings },
  };
}

const fmtPct = (pct, num, den) => (pct === null ? `n/a (${num}/${den})` : `${pct.toFixed(1)}% (${num}/${den})`);
const parenPct = pct => (pct === null ? '(n/a)' : `(${pct.toFixed(1)}%)`);
const fmtCountPctPlain = (count, pct) => `${count} ${parenPct(pct)}`;

function formatCountPctCol(pairs) {
  const numW = Math.max(1, ...pairs.map(([n]) => String(n).length));
  const pctW = Math.max(5, ...pairs.map(([, p]) => parenPct(p).length));
  return pairs.map(([n, p]) => `${String(n).padStart(numW)} ${parenPct(p).padStart(pctW)}`);
}

function renderAlignedTable(headers, rows, alignRight) {
  const widths = headers.map((h, i) => Math.max(h.length, ...rows.map(r => r[i].length)));
  const fmt = cells => cells.map((c, i) => (alignRight[i] ? c.padStart(widths[i]) : c.padEnd(widths[i]))).join('  ').trimEnd();
  return [fmt(headers), ...rows.map(fmt)].join('\n');
}

function hasOutOfScopeColumn(report, rows) {
  return (report.totals?.outOfScope ?? 0) > 0 || (report.runs?.outOfScope ?? 0) > 0 || rows.some(r => (r.outOfScope ?? 0) > 0);
}

function buildTextTable(firstHeader, items, showOutOfScope) {
  const headers = [firstHeader, 'Pool', 'Taken(%P)', 'PRs(%T)', 'Merged(%T)', 'In Review', 'Regressions', ...(showOutOfScope ? ['Out of Scope'] : [])];
  const alignRight = [false, true, true, true, true, true, true, ...(showOutOfScope ? [true] : [])];
  const takenCol = formatCountPctCol(items.map(r => [r.taken, r.takenPctOfPool]));
  const prsCol = formatCountPctCol(items.map(r => [r.opened, r.prRateTakenPct]));
  const mergedCol = formatCountPctCol(items.map(r => [r.merged, r.mergeRateTakenPct]));
  const regCol = formatCountPctCol(items.map(r => [r.reverted, r.regressionRatePct]));
  const rows = items.map((r, i) => [
    r._label,
    r.pool === null || r.pool === undefined ? '-' : String(r.pool),
    takenCol[i],
    prsCol[i],
    mergedCol[i],
    String(r.inReview ?? r.open),
    regCol[i],
    ...(showOutOfScope ? [String(r.outOfScope ?? 0)] : []),
  ]);
  return renderAlignedTable(headers, rows, alignRight);
}

function headerLine(report) {
  const refMs = parseMs(report.generatedAt);
  const dateLabel = Number.isFinite(refMs) ? fmtHeaderDate(refMs, report.window.timezone) : '';
  const boundary = report.window.dayBoundaryLabel ?? formatDayBoundaryLabel(report.window.dayStart);
  const tzLbl = report.window.timezoneLabel ?? shortTimezoneLabel(report.window.timezone);
  const scopeTag = report.scope === 'all' ? ' · all PRs' : '';
  const openTag = report.openIssues !== null ? ` · Open now: ${report.openIssues}` : '';
  return `PDD Metrics · ${report.repos.join(', ')} · ${dateLabel} (${boundary} ${tzLbl})${scopeTag}${openTag}`;
}

export function formatMetricsText(report, { details = false } = {}) {
  const windows = Array.isArray(report.windows) ? report.windows : report.daily;
  const showOos = hasOutOfScopeColumn(report, windows);
  const tableItems = windows.map(w => ({ ...w, _label: w.label }));
  if (windows.length > 1) tableItems.push({ ...report.totals, _label: 'Total' });

  const lines = [headerLine(report), '', buildTextTable('Window', tableItems, showOos)];

  if (report.byRepo.length > 1) {
    const repoItems = report.byRepo.map(r => ({ ...r, _label: r.repo }));
    lines.push('', 'By Repository', buildTextTable('Repo', repoItems, showOos));
  }
  if (report.totals.closedUnmerged > 0) {
    lines.push('', `Closed unmerged: ${report.totals.closedUnmerged} · Merged/decided: ${fmtPct(report.totals.mergeRateDecidedPct, report.totals.merged, report.totals.decided)}`);
  }
  const regressedPrs = report.prs.filter(p => p.reverted);
  if (regressedPrs.length > 0 && !details) {
    const refs = regressedPrs.map(p => `${report.repos.length > 1 ? `${p.repo}#${p.number}` : `#${p.number}`} (${p.url})`).join(', ');
    lines.push('', `Regressions (${regressedPrs.length}): ${refs}`);
  }
  if (report.runs.ledgerAvailable) {
    const r = report.runs;
    lines.push(
      '',
      `Run Outcomes (local ledger · ${r.total} run${r.total === 1 ? '' : 's'} · ${r.eligible} eligible)`,
      `  pr-opened=${r.prOpened} · already-fixed=${r.alreadyFixed} · needs-person=${r.needsPerson} · verify-hold=${r.verifyHold} · repair-exhausted=${r.repairExhausted} · failed=${r.failed} · out-of-scope=${r.outOfScope}${r.other ? ` · other=${r.other}` : ''}`,
      `  PR rate (eligible):    ${fmtPct(r.prRateEligiblePct, r.prOpened, r.eligible)}`,
    );
  }
  if (details) {
    if (report.prs.length > 0) {
      lines.push('', `PRs (${report.prs.length})`);
      for (const p of report.prs) {
        const ref = report.repos.length > 1 ? `${p.repo}#${p.number}` : `#${p.number}`;
        const title = p.title.length > 68 ? `${p.title.slice(0, 65)}...` : p.title;
        const badge = `[${p.reverted ? 'reverted' : p.state}]`.padEnd(10);
        lines.push(`  ${ref}  ${badge}  ${title}  ${p.url}`);
      }
    } else lines.push('', 'PRs: none opened in this window.');
  }
  lines.push('', `Sources: GitHub API (${report.sources.github}) · Local ledger (${report.sources.ledger === 'present' ? 'present' : 'not present on this machine'})`);
  for (const w of report.sources.warnings) lines.push(`Note: ${w}`);
  return lines.join('\n');
}

export function formatMetricsMarkdown(report, { details = false } = {}) {
  const windows = Array.isArray(report.windows) ? report.windows : report.daily;
  const showOos = hasOutOfScopeColumn(report, windows);
  const mdRow = (label, r, bold = false) => {
    const b = v => (bold ? `**${v}**` : String(v));
    const cells = [
      b(label),
      b(r.pool === null || r.pool === undefined ? '-' : r.pool),
      b(fmtCountPctPlain(r.taken, r.takenPctOfPool)),
      b(fmtCountPctPlain(r.opened, r.prRateTakenPct)),
      b(fmtCountPctPlain(r.merged, r.mergeRateTakenPct)),
      b(r.inReview ?? r.open),
      b(fmtCountPctPlain(r.reverted, r.regressionRatePct)),
      ...(showOos ? [b(r.outOfScope ?? 0)] : []),
    ];
    return `| ${cells.join(' | ')} |`;
  };
  const cols = ['Pool', 'Taken(%P)', 'PRs(%T)', 'Merged(%T)', 'In Review', 'Regressions', ...(showOos ? ['Out of Scope'] : [])];
  const sep = `|---|${cols.map(() => '---:').join('|')}|`;
  const lines = [
    `**${headerLine(report)}**`, '',
    `| Window | ${cols.join(' | ')} |`,
    sep,
    ...windows.map(w => mdRow(w.label, w)),
    ...(windows.length > 1 ? [mdRow('Total', report.totals, true)] : []),
  ];
  if (report.byRepo.length > 1) {
    lines.push('', `| Repository | ${cols.join(' | ')} |`, sep, ...report.byRepo.map(r => mdRow(`\`${r.repo}\``, r)));
  }
  if (report.runs.ledgerAvailable) {
    const r = report.runs;
    lines.push('', `**Runs (${r.total}, ${r.eligible} eligible · PR rate ${fmtPct(r.prRateEligiblePct, r.prOpened, r.eligible)}):** ${r.prOpened} pr-opened · ${r.alreadyFixed} already-fixed · ${r.needsPerson} needs-person · ${r.verifyHold} verify-hold · ${r.repairExhausted} repair-exhausted · ${r.failed} failed · ${r.outOfScope} out-of-scope${r.other ? ` · ${r.other} other` : ''}`);
  }
  if (details) {
    if (report.prs.length > 0) {
      lines.push('', `**PRs (${report.prs.length}):**`, ...report.prs.map(p => `- ${report.repos.length > 1 ? `${p.repo}#${p.number}` : `#${p.number}`} (\`${p.reverted ? 'reverted' : p.state}\`) — ${p.title} (${p.url})`));
    } else lines.push('', 'No PRs opened in this window.');
  }
  return lines.join('\n');
}
