// Prompt: prompts/cli/metrics-model.prompt.md

export const METRICS_SCHEMA = 'pdd.metrics.v1';

const HOUR_MS = 3_600_000;
const MAX_DATE_MS = 8_640_000_000_000_000;
const MAX_DAILY_BUCKETS = 366;
const DAY_START_RE = /^([01]\d|2[0-3]):([0-5]\d)$/;
const WINDOW_RE = /^(today|yesterday|([1-9]\d{0,3})([hd]))$/i;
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

const DTF_PARTS_CACHE = new Map();
const DTF_DAY_CACHE = new Map();
function cachedDtf(cache, tz, opts) {
  let dtf = cache.get(tz);
  if (!dtf) {
    dtf = new Intl.DateTimeFormat(cache === DTF_PARTS_CACHE ? 'en-CA' : 'en-US', { timeZone: tz, ...opts });
    if (cache.size >= 64) cache.clear();
    cache.set(tz, dtf);
  }
  return dtf;
}

function localParts(utcMs, timeZone) {
  const parts = cachedDtf(DTF_PARTS_CACHE, timeZone, {
    year: 'numeric', month: '2-digit', day: '2-digit',
    hour: '2-digit', minute: '2-digit', second: '2-digit', hourCycle: 'h23',
  }).formatToParts(new Date(utcMs));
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
  // Spring-forward gap: find earliest minute whose local wall time is >= target.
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
const fmtDayLabel = (ms, tz) => cachedDtf(DTF_DAY_CACHE, tz, { weekday: 'short', month: 'short', day: 'numeric' }).format(new Date(ms)).replace(',', '');

export function bucketDayForMs(utcMs, timeZone, dayStart) {
  const ds = typeof dayStart === 'string' ? parseDayStart(dayStart) : dayStart;
  const p = localParts(utcMs, timeZone);
  const cal = (p.hour * 60 + p.minute) < (ds.hour * 60 + ds.minute) ? shiftCal(p.year, p.month, p.day, -1) : { year: p.year, month: p.month, day: p.day };
  return { ...cal, isoDate: isoDateOf(cal.year, cal.month, cal.day) };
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

export function resolveTimeWindow({ nowMs = Date.now(), tz = 'UTC', dayStart = '00:00', window, since, until } = {}) {
  if (!Number.isFinite(nowMs) || Math.abs(nowMs) > MAX_DATE_MS) throw new MetricsInputError('Invalid reference clock timestamp.', 'invalid_time');
  const timezone = validateTimezone(tz), ds = parseDayStart(dayStart);
  const hasSince = since != null && String(since).trim() !== '', hasUntil = until != null && String(until).trim() !== '';
  const hasWindow = window != null && String(window).trim() !== '';
  if (hasWindow && (hasSince || hasUntil)) throw new MetricsInputError('Choose either --window or --since/--until, not both.', 'conflicting_window');
  if (hasUntil && !hasSince) throw new MetricsInputError('Option --until requires --since.', 'missing_since');

  let sinceMs, untilMs, label, inclusiveEnd = true;
  if (hasSince) {
    sinceMs = parseBound(String(since), '--since', timezone, ds);
    untilMs = hasUntil ? parseBound(String(until), '--until', timezone, ds) : nowMs;
    if (sinceMs >= untilMs) throw new MetricsInputError('Window start (--since) must be earlier than end (--until).', 'invalid_window_range');
    label = 'custom';
  } else {
    const spec = hasWindow ? String(window).trim() : '7d', wm = WINDOW_RE.exec(spec);
    if (!wm) throw new MetricsInputError(`Invalid --window "${spec}". Use today, yesterday, <N>h (e.g. 24h), or <N>d (e.g. 7d).`, 'invalid_window');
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
      } else {
        if (n < 1 || n > 365) throw new MetricsInputError('Day window must be between 1d and 365d.', 'invalid_window');
        const p = localParts(nowMs, timezone), s = shiftCal(p.year, p.month, p.day, -n);
        sinceMs = localWallToUtcMs(s.year, s.month, s.day, p.hour, p.minute, timezone); untilMs = nowMs; label = `${n}d`;
      }
    }
  }

  const firstDay = bucketDayForMs(sinceMs, timezone, ds), lastDay = bucketDayForMs(inclusiveEnd ? untilMs : Math.max(sinceMs, untilMs - 1), timezone, ds);
  const buckets = [];
  let cur = firstDay;
  for (let i = 0; i < MAX_DAILY_BUCKETS; i += 1) {
    const startMs = localWallToUtcMs(cur.year, cur.month, cur.day, ds.hour, ds.minute, timezone);
    const next = shiftCal(cur.year, cur.month, cur.day, 1);
    const endMs = localWallToUtcMs(next.year, next.month, next.day, ds.hour, ds.minute, timezone);
    buckets.push({ isoDate: cur.isoDate, label: fmtDayLabel(startMs, timezone), startIso: new Date(startMs).toISOString(), endIso: new Date(endMs).toISOString(), startMs, endMs });
    if (cur.isoDate === lastDay.isoDate) break;
    cur = { ...next, isoDate: isoDateOf(next.year, next.month, next.day) };
  }
  return {
    label, timezone, dayStart: ds.text, sinceMs, untilMs, inclusiveEnd, buckets,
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

const emptyCounts = () => ({ opened: 0, merged: 0, open: 0, closedUnmerged: 0, reverted: 0, mergedInWindow: 0 });
const emptyRuns = () => ({ total: 0, prOpened: 0, alreadyFixed: 0, needsPerson: 0, verifyHold: 0, repairExhausted: 0, failed: 0, outOfScope: 0, other: 0 });
const finalizeCounts = c => {
  const decided = c.merged + c.closedUnmerged;
  return {
    opened: c.opened, merged: c.merged, open: c.open, closedUnmerged: c.closedUnmerged,
    decided, reverted: c.reverted, cleanMerged: c.merged - c.reverted, mergedInWindow: c.mergedInWindow,
    mergeRateDecidedPct: decided > 0 ? round1((c.merged / decided) * 100) : null,
    mergeRateOpenedPct: c.opened > 0 ? round1((c.merged / c.opened) * 100) : null,
    regressionRatePct: c.merged > 0 ? round1((c.reverted / c.merged) * 100) : null,
  };
};
const finalizeRuns = r => {
  const eligible = r.total - r.outOfScope;
  return {
    total: r.total, eligible, prOpened: r.prOpened, alreadyFixed: r.alreadyFixed,
    needsPerson: r.needsPerson, verifyHold: r.verifyHold, repairExhausted: r.repairExhausted,
    failed: r.failed, outOfScope: r.outOfScope, other: r.other,
    prRateEligiblePct: eligible > 0 ? round1((r.prOpened / eligible) * 100) : null,
  };
};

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

export function calculateMetricsReport({ repos = [], windowSpec, nowMs = Date.now() } = {}) {
  const inWin = ms => Number.isFinite(ms) && ms >= windowSpec.sinceMs && (windowSpec.inclusiveEnd ? ms <= windowSpec.untilMs : ms < windowSpec.untilMs);
  const totals = emptyCounts(), runs = emptyRuns(), byRepo = [], prs = [], warnings = [];
  const dailyMap = new Map(windowSpec.buckets.map(b => [b.isoDate, { ...b, ...emptyCounts() }]));
  let openIssuesTotal = 0, openIssuesKnown = false, anyLedger = false, ghLive = 0, ghOffline = 0;

  for (const r of repos) {
    const rc = emptyCounts(), rr = emptyRuns(), ledger = Array.isArray(r.ledgerEntries) ? r.ledgerEntries : [], ledgerPrs = new Set();
    for (const e of ledger) {
      if (e?.event === 'tick' && posInt(e.prNumber)) ledgerPrs.add(e.prNumber);
      const b = inWin(parseMs(e?.at)) ? classifyLedgerRun(e) : null;
      if (b) { rr[b] += 1; rr.total += 1; runs[b] += 1; runs.total += 1; }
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
      if (!det.match) continue;
      const createdMs = parseMs(raw.createdAt ?? raw.created_at), mergedMs = parseMs(raw.mergedAt ?? raw.merged_at), closedMs = parseMs(raw.closedAt ?? raw.closed_at);
      const state = Number.isFinite(mergedMs) || String(raw.state ?? '').toUpperCase() === 'MERGED' ? 'merged' : (String(raw.state ?? '').toLowerCase() === 'open' ? 'open' : 'closed');
      if (state === 'merged' && inWin(mergedMs)) {
        rc.mergedInWindow += 1;
        totals.mergedInWindow += 1;
        const mRow = dailyMap.get(bucketDayForMs(mergedMs, windowSpec.timezone, windowSpec.dayStart).isoDate);
        if (mRow) mRow.mergedInWindow += 1;
      }
      if (!inWin(createdMs)) continue;
      const mergeSha = normSha(raw.mergeCommitSha ?? raw.merge_commit_sha ?? raw.mergeCommit?.oid);
      const reverted = state === 'merged' && (revertedPrs.has(number) || (mergeSha !== null && revertedShas.some(s => sameShaPrefix(s, mergeSha))));
      const day = bucketDayForMs(createdMs, windowSpec.timezone, windowSpec.dayStart).isoDate, dayRow = dailyMap.get(day);
      for (const acc of [rc, totals, ...(dayRow ? [dayRow] : [])]) {
        acc.opened += 1;
        if (state === 'merged') acc.merged += 1; else if (state === 'open') acc.open += 1; else acc.closedUnmerged += 1;
        if (reverted) acc.reverted += 1;
      }
      prs.push({
        repo: r.repo, number, title: String(raw.title ?? '').replace(/\s+/g, ' ').trim(), state, reverted,
        url: webPrUrl(raw, r.repo, number), headRef: String(raw.headRef ?? raw.headRefName ?? raw.head?.ref ?? ''),
        createdAt: new Date(createdMs).toISOString(), mergedAt: Number.isFinite(mergedMs) ? new Date(mergedMs).toISOString() : null,
        closedAt: Number.isFinite(closedMs) ? new Date(closedMs).toISOString() : null, day, detectedBy: det.signals,
      });
    }
    byRepo.push({ repo: r.repo, openIssues: Number.isSafeInteger(r.openIssues) && r.openIssues >= 0 ? r.openIssues : null, ledgerAvailable: Boolean(r.ledgerAvailable), githubStatus: r.githubStatus ?? 'live', ...finalizeCounts(rc), runs: finalizeRuns(rr) });
  }

  prs.sort((a, b) => (b.createdAt < a.createdAt ? -1 : b.createdAt > a.createdAt ? 1 : b.number - a.number));
  const daily = [...dailyMap.values()].map(b => ({ isoDate: b.isoDate, label: b.label, startIso: b.startIso, endIso: b.endIso, ...finalizeCounts(b) })).reverse();
  const githubSummary = repos.length > 0 && ghLive === repos.length ? 'live' : (repos.length > 0 && ghOffline === repos.length ? 'offline' : (ghLive > 0 ? 'partial' : 'unavailable'));

  return {
    schema: METRICS_SCHEMA, generatedAt: new Date(nowMs).toISOString(), repos: repos.map(r => r.repo),
    window: { label: windowSpec.label, timezone: windowSpec.timezone, dayStart: windowSpec.dayStart, sinceIso: windowSpec.sinceIso, untilIso: windowSpec.untilIso, sinceLocal: windowSpec.sinceLocal, untilLocal: windowSpec.untilLocal },
    openIssues: openIssuesKnown ? openIssuesTotal : null, totals: finalizeCounts(totals), byRepo, daily,
    runs: { ledgerAvailable: anyLedger, ...finalizeRuns(runs) }, prs,
    sources: { github: githubSummary, ledger: anyLedger ? 'present' : 'absent', warnings },
  };
}

const fmtPct = (pct, num, den) => (pct === null ? `n/a (${num}/${den})` : `${pct.toFixed(1)}% (${num}/${den})`);
const padR = (s, w) => String(s).padEnd(w);
const padL = (s, w) => String(s).padStart(w);
const shownDaysOf = report => { const active = report.daily.filter(d => d.opened > 0); return active.length > 0 ? active : report.daily.slice(0, Math.min(7, report.daily.length)); };
const textRow = (name, w, r) => `${padR(name, w)}  ${padL(r.opened, 6)}  ${padL(r.merged, 6)}  ${padL(r.open, 4)}  ${padL(r.closedUnmerged, 6)}  ${padL(r.reverted, 8)}  ${padL(fmtPct(r.mergeRateDecidedPct, r.merged, r.decided), 15)}  ${padL(fmtPct(r.mergeRateOpenedPct, r.merged, r.opened), 14)}`;
const textHeader = (label, w) => `${padR(label, w)}  ${padL('Opened', 6)}  ${padL('Merged', 6)}  ${padL('Open', 4)}  ${padL('Closed', 6)}  ${padL('Reverted', 8)}  ${padL('Merged/Decided', 15)}  ${padL('Merged/Opened', 14)}`;

export function formatMetricsText(report) {
  const t = report.totals, openSuffix = report.openIssues !== null ? ` · Open issues: ${report.openIssues}` : '';
  const lines = [
    `PDD Autopilot Metrics · ${report.repos.join(', ')}`,
    `Window: ${report.window.label} · ${report.window.sinceLocal} -> ${report.window.untilLocal} ${report.window.timezone} (day start ${report.window.dayStart})${openSuffix}`,
    '', 'Summary',
    `  Autopilot PRs opened:  ${t.opened} (${t.merged} merged · ${t.open} open · ${t.closedUnmerged} closed unmerged · ${t.reverted} reverted)`,
    `  Merge rate (decided):  ${fmtPct(t.mergeRateDecidedPct, t.merged, t.decided)}`,
    `  Merge rate (opened):   ${fmtPct(t.mergeRateOpenedPct, t.merged, t.opened)}`,
    `  Reverted / regressed:  ${fmtPct(t.regressionRatePct, t.reverted, t.merged)} of merged`,
    `  Merged in window:      ${t.mergedInWindow} Autopilot PR${t.mergedInWindow === 1 ? '' : 's'}`,
  ];
  if (report.byRepo.length > 1) {
    const rw = Math.max(12, ...report.byRepo.map(r => r.repo.length));
    lines.push('', 'By Repository', textHeader('Repo', rw), ...report.byRepo.map(r => textRow(r.repo, rw, r)));
  }
  const days = shownDaysOf(report);
  if (days.length > 0) {
    lines.push('', `Daily (${report.window.dayStart}-${report.window.dayStart} ${report.window.timezone})`, textHeader('Day', 11), ...days.map(d => textRow(d.label, 11, d)));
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
  if (report.prs.length > 0) {
    lines.push('', `Autopilot PRs (${report.prs.length})`);
    for (const p of report.prs) {
      const ref = report.repos.length > 1 ? `${p.repo}#${p.number}` : `#${p.number}`;
      const title = p.title.length > 68 ? `${p.title.slice(0, 65)}...` : p.title;
      lines.push(`  ${ref}  ${padR(`[${p.reverted ? 'reverted' : p.state}]`, 10)}  ${title}  ${p.url}`);
    }
  } else lines.push('', 'Autopilot PRs: none opened in this window.');
  lines.push('', `Sources: GitHub API (${report.sources.github}) · Local ledger (${report.sources.ledger === 'present' ? 'present' : 'not present on this machine'})`);
  for (const w of report.sources.warnings) lines.push(`Note: ${w}`);
  return lines.join('\n');
}

export function formatMetricsMarkdown(report) {
  const t = report.totals, openSuffix = report.openIssues !== null ? ` · Open issues: ${report.openIssues}` : '';
  const mdRow = (label, r, bold = false) => {
    const b = v => (bold ? `**${v}**` : String(v));
    return `| ${b(label)} | ${b(r.opened)} | ${b(r.merged)} | ${b(r.open)} | ${b(r.closedUnmerged)} | ${b(r.reverted)} | ${b(fmtPct(r.mergeRateDecidedPct, r.merged, r.decided))} | ${b(fmtPct(r.mergeRateOpenedPct, r.merged, r.opened))} |`;
  };
  const lines = [
    `**PDD Autopilot Metrics** · ${report.repos.map(r => `\`${r}\``).join(', ')} · ${report.window.label} (\`${report.window.dayStart}-${report.window.dayStart}\` \`${report.window.timezone}\`)${openSuffix}`, '',
    '| Day | Opened | Merged | Open | Closed | Reverted | Merged / Decided | Merged / Opened |',
    '|---|---:|---:|---:|---:|---:|---:|---:|',
    ...shownDaysOf(report).map(d => mdRow(d.label, d)),
    mdRow('Total', t, true),
  ];
  if (report.byRepo.length > 1) {
    lines.push('', '| Repository | Opened | Merged | Open | Closed | Reverted | Merged / Decided | Merged / Opened |',
      '|---|---:|---:|---:|---:|---:|---:|---:|', ...report.byRepo.map(r => mdRow(`\`${r.repo}\``, r)));
  }
  if (report.runs.ledgerAvailable) {
    const r = report.runs;
    lines.push('', `**Runs (${r.total}, ${r.eligible} eligible · PR rate ${fmtPct(r.prRateEligiblePct, r.prOpened, r.eligible)}):** ${r.prOpened} pr-opened · ${r.alreadyFixed} already-fixed · ${r.needsPerson} needs-person · ${r.verifyHold} verify-hold · ${r.repairExhausted} repair-exhausted · ${r.failed} failed · ${r.outOfScope} out-of-scope${r.other ? ` · ${r.other} other` : ''}`);
  }
  if (report.prs.length > 0) {
    lines.push('', `**Autopilot PRs (${report.prs.length}):**`, ...report.prs.map(p => `- ${report.repos.length > 1 ? `${p.repo}#${p.number}` : `#${p.number}`} (\`${p.reverted ? 'reverted' : p.state}\`) — ${p.title} (${p.url})`));
  } else lines.push('', 'No Autopilot PRs opened in this window.');
  return lines.join('\n');
}
