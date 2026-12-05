// Prompt: prompts/cli/request-access.prompt.md

import { createInterface } from 'node:readline';
import { performance } from 'node:perf_hooks';
import { cloudAccountsRequest } from './cloud-client.mjs';

const PATH = '/v1/accounts/request-access';
const REQUEST_TIMEOUT_MS = 65_000;
const TERMS = 'https://promptdriven.ai/terms-of-service';
const PRIVACY = 'https://promptdriven.ai/privacy-policy';
const DISCORD = 'https://discord.gg/Yp4RTh8bG7';
const SETUP_TIMEOUT_MS = 30_000;
const SKIPPED = 'Skipped. Join later with pdd request-access.';
const USE_CASES = ['personal', 'business', 'research', 'enterprise'];
const STATUSES = ['not_requested', 'pending', 'approved', 'rejected'];

function display(value) {
  return [...String(value ?? '')].filter((character) => character >= ' ' && character !== '\u007f').join('');
}

export async function runRequestAccess(options, {
  cwd, env, stdin, stdout, stderr, request = cloudAccountsRequest,
  pause = (ms) => new Promise((resolve) => setTimeout(resolve, ms)),
  now = () => performance.now(),
}) {
  const statusOnly = options['--status'] === true;
  const wait = options['--wait'] === true;
  const accept = options['--accept-terms'] === true;
  let useCase = options['--use-case'];
  const interactive = stdin.isTTY === true && stdout.isTTY === true;
  const readOnly = statusOnly || wait;
  const fail = (message, code = 1) => {
    stderr.write(message + '\n');
    return code;
  };
  if ((statusOnly && wait) || (readOnly && (accept || useCase !== undefined))) {
    return fail('Use --status or --wait separately from submission flags.', 2);
  }
  if (!readOnly && !interactive && (!accept || !useCase)) {
    return fail('Noninteractive submission requires --accept-terms and --use-case.', 2);
  }
  if (useCase !== undefined && !USE_CASES.includes(useCase)) {
    return fail('Choose personal, business, research, or enterprise.', 2);
  }
  const show = (snapshot) => {
    const state = snapshot.status === 'pending' ? 'pending review' : snapshot.status.replaceAll('_', ' ');
    stdout.write('Status: ' + state + '\n');
    const date = snapshot.reviewed_at || snapshot.requested_at;
    if (date) stdout.write('Date: ' + display(date) + '\n');
    if (snapshot.status === 'rejected' && snapshot.rejection_reason) {
      stdout.write('Reason: ' + display(snapshot.rejection_reason) + '\n');
    }
    if (snapshot.status === 'approved') stdout.write('You can now run pdd test and direct prompt execution.\n');
    if (snapshot.status === 'not_requested') stdout.write('Submit with pdd request-access.\n');
    if (snapshot.status === 'pending') stdout.write('Check later with pdd request-access --status.\n');
  };
  const send = async (method, body, timeoutMs = REQUEST_TIMEOUT_MS) => {
    const snapshot = await request(method, PATH, { cwd, env, body, timeoutMs, maxRetries: 0 });
    if (!STATUSES.includes(snapshot?.status) || !snapshot.current_terms_version) {
      throw new Error('Invalid access snapshot');
    }
    return snapshot;
  };
  try {
    let snapshot = await send('GET');
    if (wait) {
      const deadline = now() + 600_000;
      while (snapshot.status === 'pending') {
        const remaining = deadline - now();
        if (remaining <= 0) return fail('Timed out while access was pending. Check with pdd request-access --status.');
        await pause(Math.min(15_000, remaining));
        const remainingAfterPause = deadline - now();
        if (remainingAfterPause <= 0) return fail('Timed out while access was pending. Check with pdd request-access --status.');
        snapshot = await send('GET', undefined, Math.min(REQUEST_TIMEOUT_MS, remainingAfterPause));
      }
      show(snapshot);
      return snapshot.status === 'approved' ? 0 : 1;
    }
    if (statusOnly || snapshot.status !== 'not_requested') {
      show(snapshot);
      return 0;
    }
    let project;
    if (interactive && (!accept || !useCase)) {
      stdout.write('Signed in to GitHub as @' + display(snapshot.github_login) + '.\n');
      const terminal = createInterface({ input: stdin, output: stdout, terminal: true });
      const lines = terminal[Symbol.asyncIterator]();
      const ask = async (question) => {
        stdout.write(question);
        const line = await lines.next();
        return line.done ? null : line.value.trim();
      };
      try {
        useCase ??= await ask('Intended use case [personal/business/research/enterprise]? ');
        if (!USE_CASES.includes(useCase)) return fail('Choose personal, business, research, or enterprise.');
        project = await ask('What will you build? (optional) ');
        if (project === null) return fail('Request canceled.');
        stdout.write('Terms of Service (' + display(snapshot.current_terms_version) + '): ' + TERMS + '\n');
        if (!accept && !/^y(es)?$/i.test(await ask('Accept? [y/N] ') ?? '')) return fail('Terms acceptance is required to request access.');
      } finally {
        terminal.close();
      }
    }
    snapshot = await send('POST', {
      accept_terms: true,
      terms_version: snapshot.current_terms_version,
      use_case: useCase,
      ...(project ? { project_description: project } : {}),
    });
    show(snapshot);
    return 0;
  } catch (error) {
    if (error?.status === 401 || error?.code === 'missing_auth_token') return fail('Sign in with gh auth login and try again.');
    if (error?.code === 'terms_version_changed') return fail('Terms changed. Review the current Terms and run pdd request-access again.');
    if (error?.code === 'account_suspended') return fail('This account is suspended. Contact PDD support.');
    if (error?.code === 'identity_conflict') return fail('Your GitHub identity has conflicting access records. Contact PDD support.');
    return fail('PDD Cloud could not complete this request. Check with pdd request-access --status.');
  }
}

// Called by `pdd setup` in a terminal. Advisory: it never throws and never changes the setup exit code.
export async function offerAccessFromSetup({ cwd, env, stdin, stdout, request = cloudAccountsRequest }) {
  const say = (text) => stdout.write(text + '\n');
  const send = async (method, body, timeoutMs) => {
    const snapshot = await request(method, PATH, { cwd, env, body, timeoutMs, maxRetries: 0 });
    if (!STATUSES.includes(snapshot?.status) || !snapshot.current_terms_version) throw new Error('Invalid access snapshot');
    return snapshot;
  };
  try {
    say('Checking PDD Cloud access...');
    const snapshot = await send('GET', undefined, SETUP_TIMEOUT_MS);
    if (snapshot.status === 'approved') return say('PDD Cloud access: approved.');
    if (snapshot.status === 'pending') return say('PDD Cloud access: pending review. Check with pdd request-access --status.');
    if (snapshot.status === 'rejected') {
      say('PDD Cloud access: not approved.');
      if (snapshot.rejection_reason) say('Reason: ' + display(snapshot.rejection_reason));
      return say('Update your request at https://promptdriven.ai/access.');
    }
    say('Join the PDD Cloud waitlist as @' + display(snapshot.github_login) + '.');
    say('Terms of Service (' + display(snapshot.current_terms_version) + '): ' + TERMS);
    say('Privacy Policy: ' + PRIVACY);
    const terminal = createInterface({ input: stdin, output: stdout, terminal: true });
    const lines = terminal[Symbol.asyncIterator]();
    const ask = async (question) => {
      stdout.write(question);
      const line = await lines.next();
      return line.done ? null : line.value.trim();
    };
    let useCase;
    try {
      if (!/^y(es)?$/i.test(await ask('Join and accept the Terms? [y/N] ') ?? '')) return say(SKIPPED);
      const answer = await ask('Intended use case [personal/business/research/enterprise] (personal): ');
      if (answer === null) return say(SKIPPED);
      useCase = (answer || 'personal').toLowerCase();
    } finally {
      terminal.close();
    }
    if (!USE_CASES.includes(useCase)) return say('Skipped. Choose personal, business, research, or enterprise with pdd request-access.');
    const result = await send('POST', { accept_terms: true, terms_version: snapshot.current_terms_version, use_case: useCase }, REQUEST_TIMEOUT_MS);
    if (result.status === 'approved') return say('PDD Cloud access: approved.');
    say("You're on the PDD Cloud waitlist. We review every request by hand.");
    say('Check anytime with pdd request-access --status.');
    say('Say hi on Discord: ' + DISCORD);
  } catch (error) {
    if (error?.status === 401 || error?.code === 'missing_auth_token') {
      return say('To join the PDD Cloud waitlist, sign in with gh auth login, then run pdd request-access.');
    }
    say('Could not reach PDD Cloud. Join the waitlist later with pdd request-access.');
  }
}
