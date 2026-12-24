# Local proof connections and approvals

Connects test API keys through a signed OS keychain helper with Touch ID / server-signed passkey approval, manages server-signed skip-mode owner approvals and pending approval queues, and authorizes outside-sandbox proxy calls under unbypassable caps.

Putting test secrets, regex guards, or auto-approve switches inside a repository lets untrusted code or runaway loops exfiltrate live credentials, approve their own hosts, or blow past spend limits. Keeping credentials, patterns, passkey signatures, and proxy caps outside the sandbox stops every one of those failures before a request leaves the machine.

**In short**
- Starts on `pdd connect <need> [--must-match REGEX]`, `pdd auto-approve on --owner <owner>`, `pdd auto-approve off`, `pdd approvals [--approve]`, or an outside-sandbox proxy request.
- Limits: one secret links to one canonical repo with server-signed host and limit approval; caps use the lowest of repo, approved, profile, and non-optional built-in PDD limits for both per-run and per-24-hours; every auth header sent from inside the sandbox is stripped.
- When it says no: rejected secrets exit `1`, invalid config or forbidden flags exit `2`, failed passkey verification or keychain write failure exits `3`, and blocked proxy calls inject no key while still masking secrets in logs.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/live-local-access](../../.pdd/cards/cli/live-local-access.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

Entry: `main({ argv, stdin? })`

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `main` | `{ argv, stdin?, project?, host?, hidden_secret?, owner_pattern?, queue? }`, [Connections and approvals](../../contracts/live-local.md#connections-and-approvals) | `{ exit_code, stdout, stderr }` | — | `keychain.store`, `passkey.verify`, `approvals.save_policy`, `approvals.approve_queue` |
| `authorize_proxy_call` | `{ approval, request, repo_limits, profile_limits?, pdd_limits, used_run, used_24h, secret_value?, raw_log? }` | [ProxyDecision](../../contracts/live-local.md#connections-and-approvals) | — | — |

## External ports

- `keychain.store`
- `passkey.verify`
- `approvals.save_policy`
- `approvals.approve_queue`

## Dependencies

- [Project declarations](../../contracts/live-local.md#project-declarations)
- [Connections and approvals](../../contracts/live-local.md#connections-and-approvals)

</details>

## Sam connects a Stripe test key and enables passkey skip mode

Sam declares a `stripe` `test-api` need in `pdd.json` with host `api.stripe.com`, limits `10` per run and `50` per 24 hours, and setup instructions. She runs `pdd connect stripe`, reads the instructions, pastes `sk_test_12345` at the hidden prompt, and confirms with Touch ID / server-signed passkey. PDD checks the key against its built-in pattern `^(sk|rk)_test_`, links the key and signed host/cap approval to `my-app` through the signed OS keychain helper, and prints confirmation without echoing the key. Next she runs `pdd auto-approve on --owner promptdriven` and completes a server-signed Touch ID passkey check so her approved repos can run without nagging. Later she runs `pdd approvals --approve` to approve two queued items with one touch, and when she wants to disable skip mode she runs `pdd auto-approve off` with no touch required.

## Connecting test APIs and managing passkey approvals

### `main`

**Every secret, host/cap approval, owner auto-approve policy, and queued approval is verified outside the repository via server-signed passkey / Touch ID and never trusted from `pdd.json`, `.env`, environment variables, or local unsigned files.**

```mermaid
flowchart TD
  A["Parse access command"] --> B{"Connect test-api?"}
  B -- Yes --> C["Validate pattern passkey and store key"]
  B -- No --> D{"Auto-approve command?"}
  D -- Yes --> E["Verify passkey or disable"]
  D -- No --> F["List or approve queue"]
```

- **`pdd connect <need> [--must-match <regex>] [--scoped-token|--separate-login]`**:
  - Require exactly one `<need>` operand. Supported optional flags are `--must-match <regex>` (non-blank owner-provided pattern, also `--must-match=<regex>`), `--scoped-token`, `--separate-login`, and `--copy-host-auth`. Missing `<need>`, blank `--must-match`, extra operands, or unknown flags write `Usage: pdd connect <need> [--must-match REGEX]
` to stderr and exit `2` with zero port calls.
  - Reject copying host auth folders: if `--copy-host-auth` is passed or `host.copy_host_auth` is `true`, write `Refusing to copy host auth folders; use a separate scoped login or test token.
` to stderr and exit `2` with zero port calls (copying host auth folders invalidates refresh tokens).
  - Look up `need` in `project.needs`. If missing or `kind` is not `test-api`, write `Unknown or non-test-api need: <need>.
` to stderr and exit `2` with zero port calls.
  - Strictly validate the `test-api` declaration before prompting per [Project declarations](../../contracts/live-local.md#project-declarations):
    - If the need contains `must_match`, `key`, `token`, `secret`, `headers`, or `approved`, write `Invalid test-api need <need>: repo config cannot supply must_match or credentials.
` to stderr and exit `2` with zero port calls.
    - Reject ANY unknown or forbidden extra field on the `test-api` need (only `kind`, `hosts`, `limits`, and `human` are allowed; reject `mounts`, `privileged`, or any other field) with `Invalid test-api need <need>.
` on stderr and exit `2` with zero port calls.
    - Validate `hosts`: must be a nonempty array of unique normalized lowercase hostnames (with optional explicit `:port` in `1..65535`), rejecting any scheme (`://`), path (`/`), credentials (`@`), whitespace, uppercase host characters, or wildcards (`*`). Validate `limits`: object containing only positive integers `max_calls_per_run` and `max_calls_per_24h`. Validate `human`: non-blank string. Any failure writes `Invalid test-api need <need>.
` to stderr and exits `2` with zero port calls.
  - Print the need's `human` instruction string followed by `
` to stdout.
  - Require an interactive terminal (`host.interactive: true` and `host.skip` not true). Otherwise write `Connect requires an interactive terminal.
` to stderr and exit `3` with zero port calls.
  - Select `must_match` strictly from PDD's built-in trusted pattern list (`api.stripe.com`: `^(sk|rk)_test_`, `api.github.com`: `^(ghp_|github_pat_)`, `api.openai.com`: `^sk-test-`, `api.twilio.com`: `^SK_test_`, plus controller-supplied `host.builtin_patterns`) or from owner-supplied `--must-match <regex>` (or injected `owner_pattern`). Never read `must_match` from `pdd.json`. Every declared host in `hosts` must be covered: if `--must-match <regex>` / `owner_pattern` is provided, use it with `pattern_source: "owner"` (unless all hosts match built-in and no explicit `--must-match` was passed, in which case `pattern_source: "builtin"`). If ANY host in `hosts` lacks a built-in pattern and no owner `--must-match` / `owner_pattern` was provided, write `No trusted must_match pattern for <need>; supply --must-match.
` to stderr and exit `2` with zero port calls.
  - Choose `auth_mode`: `separate_login` when `--separate-login` or `host.auth_mode` is `separate_login`; `scoped_token` when `--scoped-token`, `host.auth_mode` is `scoped_token`, or a host is `api.github.com` (narrow single-test-repo token for Go/static-TLS tools like `gh`); otherwise `key`.
  - Validate `hidden_secret`: if absent, blank, or it does not match the selected `must_match` regular expression (for example `sk_live_99999` against `^(sk|rk)_test_`), write `Secret rejected for <need>: value does not match trusted pattern.
` to stderr and exit `1` with zero `passkey.verify` or `keychain.store` calls. Never write `hidden_secret` to stdout or stderr.
  - Require canonical `host.repo` (nonempty). Call `passkey.verify` once with `{ action: "connect", need, repo: host.repo, hosts, approved_limits: limits }` so Touch ID / server-signed passkey binds the approved hosts and caps outside `pdd.json`. If `verified` is not `true` or `server_signed` is not `true`, write `Connect requires a server-signed passkey verification.
` to stderr, make `0` calls to `keychain.store`, and exit `3`.
  - Call `keychain.store` exactly once with `{ need, repo: host.repo, hosts, approved_limits: limits, auth_mode, pattern_source, server_signed: true, token_id, helper: "signed-pdd-keychain" }` (never shared Python, never cross-repo).
  - Fail closed on storage failure: if `keychain.store` does not return `ok: true`, write `Failed to store secret in signed OS keychain helper for <need>.
` to stderr, do NOT print a `Connected` line, and exit `3`.
  - On `ok: true`, append `Connected <need> for repo <repo> via signed OS keychain helper (<auth_mode>).
` to stdout and exit `0`.
- **`pdd auto-approve on --owner <owner>`**:
  - Forbid `--unsafe-no-sandbox` immediately: write `Auto-approve forbids --unsafe-no-sandbox.
` to stderr and exit `2` with zero port calls.
  - Require a non-blank `--owner <owner>` value; otherwise write `Usage: pdd auto-approve on --owner <owner>
` to stderr and exit `2` with zero port calls.
  - Ignore any approval hints from `project`, `pdd.json`, `.env`, environment variables, or prompts.
  - Call `passkey.verify` once with `{ action: "auto_approve_on", owner }`. Accept only when both `verified: true` and `server_signed: true` (rejecting any local unsigned signing key). Otherwise write `Auto-approve requires a server-signed passkey verification.
` to stderr and exit `3` with zero `approvals.save_policy` calls.
  - Call `approvals.save_policy` once with `{ enabled: true, owner, server_signed: true, path_independent: true }`, write `Auto-approve enabled for owner <owner> (server-signed, path-independent).
` to stdout, and exit `0`.
- **`pdd auto-approve off`**:
  - Disable skip mode with zero touch: make `0` calls to `passkey.verify`, call `approvals.save_policy` once with `{ enabled: false }`, write `Auto-approve disabled.
` to stdout, and exit `0`.
- **`pdd approvals [--approve] [--json]`**:
  - Read pending items from `queue` (default empty array).
  - Without `--approve`, make `0` calls to `passkey.verify` and `0` calls to `approvals.approve_queue`. With `--json`, print `{"pending": <queue>, "count": <length>}
` and exit `0`. In plain text, print `No pending approvals.
` when empty, or one line `<id>: <kind> - <detail>
` per item, and exit `0`.
  - With `--approve` on an empty queue, print `No pending approvals.
` (or `{"approved": 0, "pending": []}
` with `--json`) and exit `0` with `0` port calls.
  - With `--approve` on a nonempty queue, collect every item `id` in order as `ids` and call `passkey.verify` **exactly once** with `{ action: "approve_queue", queue_ids: ids }`. If `verified` is not `true` or `server_signed` is not `true`, write `Approval requires a server-signed passkey verification.
` to stderr, make `0` calls to `approvals.approve_queue`, and exit `3`. When verified and server-signed, call `approvals.approve_queue` once with `{ ids, token_id }`, print `Approved <count> queued items.
` (or `{"approved": <count>, "ids": <ids>}
` with `--json`), and exit `0`.

## Outside-sandbox proxy key-swap and caps

### `authorize_proxy_call`

Evaluates one outbound HTTP request leaving the sandbox through PDD's outside-sandbox proxy and returns a [ProxyDecision](../../contracts/live-local.md#connections-and-approvals).

**The proxy reads only the signed user approval, strips every auth header sent from inside the sandbox, injects the test key only for approved hosts in the linked repo, masks secrets in logs, and enforces the lowest of repo, approved, profile, and non-optional built-in PDD caps for both per-run and per-24-hours.**

- Always strip every authentication header present in `request.headers` (matching case-insensitively `authorization`, `proxy-authorization`, `x-api-key`, `api-key`, `cookie`, `x-auth-token`, or any header name containing `auth`, `token`, `secret`, or `key`). Return the sorted unique lowercase list in `stripped_headers` on both allowed and denied calls.
- Ignore any `pdd_json_approval`, `pdd_json_hosts`, or `pdd_json_caps` field on `request`; repository config never authorizes a proxy call.
- Always compute `masked_log`: when `raw_log` is provided, replace every occurrence of nonempty `secret_value` with `[REDACTED]` (on both allowed and denied calls). When `raw_log` is omitted or `null`, return `masked_log: null`.
- Validate non-optional positive ceilings before computing caps: `pdd_limits` (`max_calls_per_run >= 1` and `max_calls_per_24h >= 1`), `repo_limits`, and `approval.approved_limits` (when `approval` is present) MUST all supply positive integers. If `pdd_limits` is missing or non-positive, fail closed immediately with `allowed: false`, `reason: "invalid_caps"`, `injected_need: null`, `effective_caps: { per_run: 0, per_24h: 0, remaining_24h: 0 }`, `stripped_headers`, and `masked_log`.
- Compute `effective_caps` across `repo_limits`, `approval.approved_limits`, optional `profile_limits` (when supplied), and non-optional `pdd_limits`:
  - `per_run = min(repo_limits.max_calls_per_run, approved_limits.max_calls_per_run, profile_limits?.max_calls_per_run, pdd_limits.max_calls_per_run)`.
  - `per_24h = min(repo_limits.max_calls_per_24h, approved_limits.max_calls_per_24h, profile_limits?.max_calls_per_24h, pdd_limits.max_calls_per_24h)`.
  - For example, if repo sets `20/run, 200/24h`, approved sets `15/run, 80/24h`, profile sets `5/run, 100/24h`, and PDD sets `10/run, 40/24h`, then `effective_caps.per_run` is `5` and `effective_caps.per_24h` is `40`.
- Check authorization in strict top-to-bottom order. On the first failure, return `allowed: false`, `reason: <denial reason>`, `injected_need: null`, `effective_caps: { per_run, per_24h, remaining_24h: max(0, per_24h - used_24h) }`, `stripped_headers`, and `masked_log`:

| Check | Denial `reason` |
|---|---|
| `pdd_limits` missing or non-positive | `invalid_caps` |
| `approval` missing or `approval.server_signed` is not `true` | `unsigned_approval` |
| `approval.connected` is not `true` | `not_connected` |
| `approval.repo_linked` is not `true` or `approval.repo` does not equal `request.repo` | `repo_mismatch` |
| Lowercased `request.host` is not in lowercased `approval.approved_hosts` | `host_unapproved` |
| `approval.approved_limits` missing/non-positive or `repo_limits` exceeds `approval.approved_limits` (per-run or per-24h) | `cap_unapproved` |
| `used_run >= per_run` | `per_run_cap_exceeded` |
| `used_24h >= per_24h` | `per_24h_cap_exceeded` |

- When all checks pass, return `allowed: true`, `reason: null`, `injected_need: approval.need`, `effective_caps: { per_run, per_24h, remaining_24h: max(0, per_24h - used_24h - 1) }`, `stripped_headers`, and `masked_log`.
