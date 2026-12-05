// Prompt: prompts/cli/accounts-cli.prompt.md

import { redactSecrets } from '../secret-redaction.mjs';
import { computeLeftPercent, sanitizeLabel, sanitizeStatusText } from './cli-format.mjs';
import { extractAccountResetCredits } from './reset-advisory.mjs';
import { isOwnedAccount } from './share-helpers.mjs';

const missing = '—';
const providers = ['codex', 'claude', 'agy'];
const providerNames = ['Codex', 'Claude', 'Antigravity'];
const states = ['ready', 'cooling', 'draining', 'paused', 'reauth_required'];
const statusColors = [32, 33, 33, 36, 31];
const legend = '* = used by default   % = quota left   RC = reset credits left   times are your time zone';

function timestamp(value) {
  const iso = typeof value === 'string' ? value.trim() : '';
  const parts = /^(\d{4})-(\d{2})-(\d{2})[Tt ](?:[01]\d|2[0-3]):[0-5]\d:([0-5]\d|60)(?:\.\d+)?(?:[Zz]|[+-]\d{2}:\d{2})$/.exec(iso);
  if (!parts) return null;
  const [, year, month, day] = parts.map(Number);
  const calendar = new Date(0);
  calendar.setUTCFullYear(year, month - 1, day);
  if (calendar.getUTCMonth() !== month - 1) return null;
  // Chrono represents RFC 3339 leap seconds as an offset from second 59.
  const leapSecond = parts[4] === '60';
  const ms = Date.parse(leapSecond ? `${iso.slice(0, 17)}59${iso.slice(19)}` : iso);
  return Number.isFinite(ms) ? ms + (leapSecond ? 1000 : 0) : null;
}

function quotaLeft(used, reset, observed) {
  const left = computeLeftPercent(used);
  return left === 100 && reset === null && !observed ? null : left;
}

function coolingReturn(account, fiveReset, weekReset) {
  const blockedUntil = timestamp(account.cooling_until);
  if (blockedUntil !== null) return blockedUntil;
  const exhausted = [];
  if (typeof account.five_hour_used_percent === 'number' && account.five_hour_used_percent >= 100) exhausted.push(fiveReset);
  if (typeof account.weekly_used_percent === 'number' && account.weekly_used_percent >= 100) exhausted.push(weekReset);
  if (!exhausted.length) return weekReset ?? fiveReset;
  return exhausted.includes(null) ? null : Math.max(...exhausted);
}

function formatRow(cells, widths, color) {
  const row = useColor => cells.map(([word, code, suffix = ''], index) => {
    const padding = ' '.repeat(widths[index] - Array.from(word + suffix).length);
    const text = useColor && code ? `\x1b[${code}m${word}\x1b[0m${suffix}` : word + suffix;
    return [2, 3, 6].includes(index) ? padding + text : text + padding;
  }).join('  ').trimEnd();
  const plain = row(false);
  const safe = redactSecrets(plain);
  return color && safe === plain ? row(true) : safe;
}

export function renderAccountsTable(accounts, pendingInvites, activeByProvider, { nowMs, wide, color }) {
  const lines = [];
  if (accounts.length) {
    const dateFormatter = new Intl.DateTimeFormat('en-US', {
      weekday: 'short', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', hourCycle: 'h23',
    });
    const date = ms => {
      if (ms === null) return missing;
      if (wide) return new Date(ms).toISOString();
      const parts = Object.fromEntries(dateFormatter.formatToParts(ms).map(({ type, value }) => [type, value]));
      return `${parts.weekday} ${parts.month}/${parts.day} ${parts.hour}:${parts.minute}`;
    };
    const groups = new Map();
    for (const account of accounts) {
      const provider = account.provider ?? '-';
      const active = activeByProvider?.[provider];
      const isDefault = Boolean(account.account_id && active?.account_id === account.account_id);
      const state = account.state;
      const fiveReset = timestamp(account.five_hour_reset_at);
      const weekReset = timestamp(account.weekly_reset_at);
      const asOf = timestamp(account.quota_as_of);
      const observed = (asOf ?? timestamp(account.last_refresh_at) ?? timestamp(account.refreshed_at)) !== null;
      const credits = extractAccountResetCredits(account, nowMs);
      if (!groups.has(provider)) groups.set(provider, []);
      groups.get(provider).push({
        account, active: isDefault ? active : null, state, fiveReset, weekReset, credits,
        rank: states.includes(state) ? states.indexOf(state) : states.indexOf('draining'),
        label: sanitizeStatusText(account.label ?? account.account_id) || missing,
        five: quotaLeft(account.five_hour_used_percent, fiveReset, observed),
        week: quotaLeft(account.weekly_used_percent, weekReset, observed),
        asOf,
        wake: state === 'cooling' ? coolingReturn(account, fiveReset, weekReset) : null,
      });
    }
    const rankProvider = provider => providers.includes(provider) ? providers.indexOf(provider) : providers.length;
    const keys = [...groups.keys()].sort((a, b) => rankProvider(a) - rankProvider(b) || (a < b ? -1 : Number(a > b)));
    const notes = [], summaries = [], sections = [];
    const percent = value => value === null ? [missing] : [`${value}%`, value >= 50 ? 32 : value >= 20 ? 33 : 31];
    for (const provider of keys) {
      const group = groups.get(provider);
      const title = providerNames[providers.indexOf(provider)] ?? sanitizeStatusText(provider);
      const rows = group.sort((a, b) => Number(Boolean(b.active)) - Number(Boolean(a.active)) || a.rank - b.rank
        || (a.state === 'ready' ? (b.week ?? -1) - (a.week ?? -1) : 0)
        || (a.state === 'cooling' ? (a.wake ?? Infinity) - (b.wake ?? Infinity) : 0))
        .map(row => {
          const { account, active, label, state, credits } = row;
          const owned = isOwnedAccount(account);
          const owner = owned ? 'you' : sanitizeStatusText(account.owner_login) || missing;
          const signIn = state === 'reauth_required';
          const status = signIn ? 'sign in' : sanitizeStatusText(state);
          const hasCredits = provider === 'codex' || credits.known;
          const cells = [
            [`${active ? '*' : ' '} ${label}`], [owner],
            percent(signIn ? null : row.five),
            percent(signIn ? null : row.week), [date(signIn ? null : row.weekReset)],
            [status, statusColors[states.indexOf(state)]],
            [hasCredits ? (signIn ? missing : String(credits.available_count ?? missing)) : ''],
            [hasCredits ? date(signIn ? null : timestamp(credits.earliest_expires_at)) : ''],
          ];
          if (signIn) {
            const enrolled = account.label;
            const safeLabel = typeof enrolled === 'string' && enrolled && sanitizeLabel(enrolled, '') === enrolled
              && redactSecrets(enrolled) === enrolled;
            let instruction = 'No enrollment command is available for this account.';
            if (providers.includes(provider)) {
              const native = provider === 'agy' ? 'With native pdd, ' : '';
              instruction = safeLabel ? `${native}pdd accounts add --provider ${provider} --label ${enrolled} --replace`
                : 'Check the enrolled label before replacing this account.';
            }
            notes.push(`(${notes.length + 1}) ${owned ? '' : `Owner ${owner}: `}${instruction}`);
            cells[5].push(` (${notes.length})`);
          }
          if (wide) {
            const refresh = signIn ? null : timestamp(account.last_refresh_at ?? account.refreshed_at ?? active?.last_refresh_at);
            const expiry = signIn ? null : timestamp(account.access_token_expires_at ?? active?.access_token_expires_at ?? active?.expires_at);
            cells.push([date(signIn ? null : row.fiveReset)], [date(refresh)],
              [expiry !== null && expiry <= nowMs ? `expired ${date(expiry)}` : date(expiry)], [date(signIn ? null : row.asOf)]);
          }
          return cells;
        });
      const counts = new Map();
      let firstBack;
      for (const row of group) {
        counts.set(row.state, (counts.get(row.state) ?? 0) + 1);
        if (row.wake !== null && (!firstBack || row.wake < firstBack.wake)) firstBack = row;
      }
      const summary = [...new Set([...states, ...counts.keys()])].filter(state => counts.has(state))
        .map(state => `${counts.get(state)} ${state === 'reauth_required' ? (counts.get(state) === 1 ? 'needs sign-in' : 'need sign-in') : sanitizeStatusText(state)}`);
      summaries.push(`${title}: ${summary.join(', ')}.${firstBack ? ` First one back: ${firstBack.label}, ${date(firstBack.wake)}.` : ''}`);
      sections.push({ title: title.toUpperCase(), rows });
    }
    const showCredits = sections.some(({ rows }) => rows.some(row => row[6][0]));
    const header = [sections[0].title, '', '5H', 'WEEK', 'WEEK RESETS', 'STATUS',
      showCredits ? 'RC' : '', showCredits ? 'RC EXPIRES' : ''];
    if (wide) header.push('5H RESETS', 'TOKEN REFRESH', 'TOKEN EXPIRES', 'QUOTA AS OF');
    const allRows = sections.flatMap(section => section.rows);
    const widths = header.map((heading, column) => allRows.reduce(
      (width, row) => Math.max(width, Array.from(row[column][0] + (row[column][2] ?? '')).length),
      Array.from(heading).length,
    ));
    sections.forEach(({ title, rows }, index) => {
      if (index) lines.push('', redactSecrets(title));
      else lines.push(formatRow(header.map(value => [value]), widths, false));
      for (const row of rows) {
        lines.push(formatRow(row, widths, color));
      }
    });
    lines.push('', wide ? legend.replace('times are your time zone', 'times are UTC') : legend, ...notes.map(line => redactSecrets(line)), ...summaries.map(line => redactSecrets(line)));
  } else {
    lines.push('No Cloud accounts enrolled. Run pdd accounts add or pdd accounts import.');
  }

  const listedIds = new Set(accounts.map(account => account.account_id).filter(Boolean));
  const invites = pendingInvites.filter(invite => !listedIds.has(invite?.account_id));
  if (invites.length) {
    lines.push('', 'Pending share invites:');
    for (const invite of invites) {
      lines.push(redactSecrets(`  ${invite.invite_id}  ${invite.label ?? '-'}  ${invite.provider ?? '-'}  from ${invite.owner_login ?? 'unknown'}  (accept: pdd accounts accept ${invite.invite_id})`));
    }
  }
  return lines.join('\n');
}
