// Prompt: prompts/cli/request-access.prompt.md

import { createInterface } from 'node:readline';
import { performance } from 'node:perf_hooks';
import { cloudAccountsRequest } from './cloud-client.mjs';

const PATH = '/v1/accounts/request-access';
const TERMS = 'https://promptdriven.ai/terms-of-service';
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
  const send = async (method, body) => {
    const snapshot = await request(method, PATH, { cwd, env, body, maxRetries: 0 });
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
        if (now() >= deadline) return fail('Timed out while access was pending. Check with pdd request-access --status.');
        snapshot = await send('GET');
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

// The interpreter owns admission. Convert its classified enrollment error
// into CLI guidance at the HTTP seam, before the JS client formats it.
export async function accessGuidanceFetch(input, init) {
  const response = await fetch(input, init);
  if (response.status !== 403) return response;
  const type = response.headers.get('content-type') ?? '';
  if (!type.includes('application/json')) return response;
  const body = await response.clone().json().catch(() => null);
  const error = body?.error;
  const code = error?.code ?? body?.code;
  if (!['no-cloud-access', 'signup-required'].includes(code)) return response;
  const state = error?.details?.state ?? error?.details?.access_state ?? body.state;
  const command = ['pending', 'rejected'].includes(state) ? 'pdd request-access --status' : 'pdd request-access';
  const message = 'PDD Cloud access is required. Run ' + command + '.';
  const headers = new Headers(response.headers);
  headers.delete('content-length');
  headers.delete('content-encoding');
  return new Response(JSON.stringify({ ...body, error: { ...error, code: 'no-cloud-access', message } }), {
    status: response.status,
    headers,
  });
}
