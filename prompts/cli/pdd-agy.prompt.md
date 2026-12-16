---
kind: native-only
reason: live subprocess signals, private session directories, TLS certificates, CONNECT sockets, and streaming HTTP cannot be faked by bound ports
---
# PDD Antigravity launcher

Runs the stock Antigravity CLI (`agy`) through a revocable PDD Cloud gateway lease with a loopback TLS proxy, a private sign-in folder, shared personal conversation history, and model-group-aware seat selection.

Team members share Antigravity quota pools without leaking OAuth tokens into child processes or losing their own chats. Every session must isolate sign-in secrets, route only approved Google API hosts through the PDD Cloud gateway, and tear down its temporary folder and lease even after a crash.

**In short**
- Starts when a person runs `pdd agy` or `pdd-agy` in a terminal.
- Limits: shared lease heartbeat timeout is `2500` ms, quota at or below `1%` counts as depleted, TLS interception applies only to 4 Google hosts on port `443`, and `POST /token` body inspection caps at `64` KiB.
- When it fails: startup errors abort before launching `agy`, release any unused lease, and omit token material from error text; a missing `agy` binary exits `127`.

![Inputs, outputs and dependencies of cli/pdd-agy](../../.pdd/cards/cli/pdd-agy.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Port | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `select_agy_seat` | `{ accounts, active_default?, requested_model?, pinned_label? }` | `{ preferred_label?, skip_account_ids: text[], fallback_notice? }` | `no_ready_account` | — |
| `prepare_agy_session_profile` | `{ personal_home, lease, launcher_pid? }` | `{ session_dir, session_home, ca_cert_path }` | `unsafe_runtime_dir`, `symlink_refused` | `fs.write` |
| `start_agy_gateway_proxy` | `{ lease, ca_cert }` | `{ listen_addr, proxy_user, proxy_pass, shutdown }` | `proxy_bind_failed` | `net.listen`, `http.stream` |
| `run_pdd_agy` | `{ argv: text[], cwd, env }` | `{ exit_code: int }` | `agy_not_found`, `invalid_lease` | `accounts-cli.run_accounts_cli`, `login-pool.lease_cloud_account`, `secret-redaction.redactSecrets`, `process.spawn` |

## External ports

- `fs.write`
- `net.listen`
- `http.stream`
- `process.spawn`

## Dependencies

- [Cloud accounts CLI](accounts-cli.prompt.md)
- [Cloud accounts and login pool](login-pool.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [AgentWrapperConfig](../../contracts/accounts.md#agentwrapperconfig)
- [SeatLease](../../contracts/accounts.md#seatlease)
- [LeaseRequest](../../contracts/accounts.md#leaserequest)
- [LeaseResponse](../../contracts/accounts.md#leaseresponse)

</details>

## One session from start to exit: a run with Sam

This launcher runs real subprocesses, TLS sockets, and OS signals, so only the checks on a real machine at the end of this page test it.

1. Start and flags. At 10:00 Sam runs `pdd agy --conversation c-42` in `~/work/shop`. The launcher sweeps dead `session-*` and zero-PID `lease-*` folders under the runtime lock without touching live sessions, symlinks, or foreign-owned folders. It accepts leading `--pdd-help` (which prints wrapper help reminding Sam to put `--account LABEL` before Antigravity flags, with zero Cloud calls) and leading `--account LABEL` (which pins a private lease with rotation off). Once `--conversation` appears, every remaining token is forwarded to `agy` verbatim in order.
2. Seat choice and lease. Sam did not pass `--model` or `--account`, so `select_agy_seat` picks a Gemini-healthy seat (`agy-team-1`) and `lease_cloud_account` joins or opens a shared Cloud lease `ls-9f2a`.
3. Private home (`prepare_agy_session_profile`). The launcher creates a `0700` session directory containing a `0600` `session.json` (recording Sam's verified canonical `personal_home` and `launcher_pid`) and an ephemeral CA public certificate (distinct CA and leaf common names with standard CA and server-auth X.509 key usages so clients trusting `AGY_CA_CERT` verify the chain) whose private key stays strictly in memory. It stages a `0600` placeholder token JSON (`access_token: "pdd-agy-placeholder"`, `id_token_email` from the lease or `agy@pdd.invalid`). It links Sam's personal home and `.gemini/antigravity-cli`, `.gemini/antigravity`, and `.gemini/config` data while keeping OAuth files (`~/.gemini/oauth_creds.json` excluded for both direct entries and any indirect symlink whose resolved target points to `~/.gemini/oauth_creds.json`), ACP and plugin credential caches, onboarding state, daemons, sockets, lockfiles, and temp files strictly private. On Unix it links the conversation summary SQLite database directly to its real path (without staging WAL or journal sidecars separately) and stages `last-conversation` JSON with atomic non-clobbering write-back. Tools Sam starts during the session can store data in her personal XDG directories, so a virtual environment can still use its Python interpreter after she exits.
4. Loopback TLS proxy (`start_agy_gateway_proxy`). The launcher binds a loopback proxy with random per-session Basic proxy credentials (`proxy_user`, `proxy_pass`). **Only Antigravity's own gateway calls (`daily-cloudcode-pa.googleapis.com`, `cloudcode-pa.googleapis.com`, and `www.googleapis.com` carrying `Authorization: Bearer pdd-agy-placeholder`) on port `443` route to `/v1/agy-gateway/{lease_id}/{host}{path}` with the lease grant and redirects disabled.** Requests without matching proxy credentials get `407`, and proxy credentials are never forwarded upstream. On `oauth2.googleapis.com`, `POST /token` terminates locally with the placeholder token only when its form-encoded or JSON body (capped at `64` KiB; larger payloads return `413`) contains a single `refresh_token` field/key whose value is `pdd-agy-placeholder` (duplicate `refresh_token` fields or JSON keys fail closed). Every other `oauth2.googleapis.com` request (such as third-party `POST /token`, `GET /tokeninfo`, or `POST /revoke`) and every `www.googleapis.com` request without an exact `Bearer pdd-agy-placeholder` header (matching `Bearer` case-insensitively) passes through transparently to the caller's own `https://{host}{path}` target (matching TCP passthrough for other Google hosts, not a new `pdd`-initiated outbound endpoint) with the caller's headers and body preserved, redirects disabled, zero gateway grant injection, and no lease invalidation. An optional loopback-only `PDD_AGY_DIRECT_UPSTREAM_URL` (stripped from the child environment) redirects those direct passthrough calls to `{origin}/{host}{path}` for offline tests, and is accepted only when both the Cloud Accounts URL (`PDD_ACCOUNTS_URL`/`PDD_CLOUD_URL`) and the leased gateway route are also loopback origins; non-loopback overrides or production-gateway sessions with `PDD_AGY_DIRECT_UPSTREAM_URL` set fail closed before spawning `agy`. Telemetry (`play.googleapis.com`) and updater hosts return `403`, and every other destination is blind-tunneled with no TLS interception and no grant injection.
5. Launch and stdio. The launcher spawns stock `agy --conversation c-42` with inherited stdio, `HTTPS_PROXY` and `https_proxy` set to the loopback proxy, `AGY_CA_CERT` pointing to the ephemeral CA cert, `AGY_CLI_FORCE_FILE_TOKEN_STORAGE=true`, `PDD_AGY_LAUNCHER_PID` set, and ambient ADC, API-key, Cloud, and GitHub tokens stripped from the child environment. Pre-existing `NO_PROXY` and `no_proxy` entries are preserved (for example `localhost`, `127.0.0.1`, `.corp.internal`, or `storage.googleapis.com`) while stripping `*` and any domain, suffix, or host entry that would bypass the proxy's managed hosts (`daily-cloudcode-pa.googleapis.com`, `cloudcode-pa.googleapis.com`, `www.googleapis.com`, `oauth2.googleapis.com`, `play.googleapis.com`, and the updater host); if all entries of a variable are stripped, that variable is omitted. If Sam runs a nested `pdd agy` or `pdd accounts` inside that session, it reads `session.json` to resolve her verified canonical `personal_home` instead of nesting session folders.
6. Exit and cleanup. Sam finishes at 10:12 and exits `agy` with status `0`. If `agy` instead runs and exits non-zero (with no spawn error and no interrupting signal) while a leading-only PDD wrapper flag (`--account`, `--account=*`, `--allow-credits`, `--no-credits`, or `--pdd-help`) appeared in the forwarded arguments before `--`, the launcher writes one hint line to `stderr` for the first such flag: `Hint: put <flag> right after pdd agy, before agy flags.` (showing `--account <label>` for `--account` or `--account=*` without echoing the supplied value). It prints no hint when `agy` exits `0`, fails to spawn, is interrupted by a signal, or when the flag was leading or appeared after `--`. An external cleanup worker (watching `PDD_AGY_LAUNCHER_PID` on Unix and the parent-death signal on Linux) shuts down the proxy, removes the temporary session folder, and releases the lease reference even if the launcher crashes.

## Where session tools keep their files

**The child uses the session `HOME` and `USERPROFILE`, with XDG defaults rooted in the verified canonical `personal_home`.** The session has its own `.gemini` directory and keeps private Antigravity files there.

| Variable | Default |
|---|---|
| `XDG_DATA_HOME` | `<personal_home>/.local/share` |
| `XDG_CONFIG_HOME` | `<personal_home>/.config` |
| `XDG_CACHE_HOME` | `<personal_home>/.cache` |
| `XDG_STATE_HOME` | `<personal_home>/.local/state` |

Each default applies when the caller's value is missing, empty, or all whitespace. The child receives every other caller value verbatim, including relative paths.

Git uses the caller's `GIT_CONFIG_GLOBAL` when supplied. Otherwise, when exactly one global configuration file exists, Git gets its original path so relative includes resolve from the file's original location. The candidates are `<personal_home>/.gitconfig` and `git/config` under the child's absolute `XDG_CONFIG_HOME`. With both or neither file present, or with a relative `XDG_CONFIG_HOME`, Git keeps its usual lookup and precedence.

## Seat choice, shared leases, and stream invalidation

**A seat with quota at or below `1%` in either its 5-hour or weekly window counts as depleted for that model group.**

- Model-group mapping: inspect `--model` or `-m` before `--`. Values starting with `gemini` map to `gemini`; values starting with `claude` or `gpt` map to `claude_gpt`.
- Plain `pdd agy` (no `--model`, no `--account`) is Gemini-first: it keeps a healthy saved `active.agy` default, else prefers seats that also have usable `claude_gpt` quota, then soonest reset, then highest remaining quota. Only when zero seats have usable Gemini quota does it fall back to a `claude_gpt` seat and print `All Antigravity seats are at 0% Gemini. Using <label> (Claude/GPT <pct>% left).` on `stderr`.
- Explicit `--model claude-*` or `gpt-*` prefers seats whose `gemini` group is depleted so Gemini-healthy seats stay available for Gemini runs.
- Pinned `--account LABEL` honors the pin and prints a warning on `stderr` if the requested model group is depleted.
- Pinned launches use an isolated lease with `auto_rotate: false` and `allow_cooling: true`. An explicit `--account LABEL` takes priority. A launch without `--account` also uses the saved label when it is nonempty and the saved seat has `state: "cooling"`, `auto_rotate: false`, and boolean `pinned_while_cooling: true`. Without that marker, a cooling seat uses normal ready-account selection.
- Background heartbeat: while an active session runs (including 48h+ teammate runs within the `7-day max` / `24-hour idle` TTL window), the background heartbeat updates `expires_at` (and `last_heartbeat_at`) on HTTP `200`. On HTTP `401` or `403`, the heartbeat stops immediately and invalidates/clears the local shared lease (`shared.json` and lease invalidation flag under the runtime lock) without minting a replacement lease. When a heartbeat moves the lease to a different account, the saved lease records the new account ID, label, ownership, and owner login. Missing details on the new account clear the old values. A heartbeat that keeps or omits the account ID preserves details that the reply omits or sets to `null`. An older session may update its own lease while it still runs. Its heartbeat and cleanup cannot recreate the shared pointer or replace a newer lease.
- Shared lease verification: before joining an existing shared lease, require a live reference, enough remaining lifetime, a clear invalidation flag, a `2500` ms heartbeat check, and a cached `GET /v1/accounts` check confirming a non-empty bound `account_id` that is not cooling, paused, `reauth_required`, revoked, or depleted for the target model group.
- Stream invalidation: any forwarded gateway HTTP `429`, `401`, or `403` — or an HTTP `200` stream containing `RESOURCE_EXHAUSTED`, `insufficient_quota`, `quota_exhausted`, or `AI credits balance is too low` — marks the unpinned lease invalidated and clears `shared.json` under the runtime lock while still streaming the response unbuffered.

For example: Sam runs `pdd agy --model claude-sonnet` when seat `a` has `90%` Gemini and `80%` Claude/GPT while seat `b` has `0%` Gemini and `75%` Claude/GPT. The selector picks seat `b` to save seat `a`'s Gemini quota.

## When something goes wrong

**Startup failures abort before `agy` starts, release any unused lease, and never print token material.**

| What goes wrong | What the person or caller sees | What the wrapper does next |
|---|---|---|
| No enrolled seat has usable quota (`no_ready_account`) | Redacted error on `stderr`, non-zero exit | Does not spawn `agy` |
| Runtime directory is foreign-owned or contains a symlink (`unsafe_runtime_dir`, `symlink_refused`) | Redacted error on `stderr`, non-zero exit | Releases any unused lease and exits without creating files |
| Cloud returns an invalid lease (`invalid_lease`) or CA/proxy setup fails (`proxy_bind_failed`) | Redacted error on `stderr`, non-zero exit | Releases any unused lease, removes partial session dir, exits before spawning `agy` |
| Stock `agy` executable is missing (`agy_not_found`) | Redacted error on `stderr`, exit `127` | Shuts down proxy, removes session dir, releases lease reference |
| Proxy receives a request with wrong Basic credentials | HTTP `407` to the caller | Drops the request without forwarding credentials upstream |
| Child sends `POST oauth2.googleapis.com/token` over `64` KiB | HTTP `413` to the caller | Rejects the oversized body locally without forwarding upstream |
| Child contacts a telemetry or updater host | HTTP `403` to the child | Blocks the request locally without calling PDD Cloud |
| Forwarded gateway returns `429`, `401`, `403`, or a low-credit HTTP `200` stream | Full unbuffered response reaches `agy` | Marks unpinned lease invalidated and clears `shared.json` under lock |
| Launcher is killed mid-session (`SIGKILL` or crash) | Child process terminates with its exit status | External cleanup worker removes the session dir and releases the lease reference |
| Wrapped `agy` exits non-zero with a PDD wrapper flag (`--account`, `--account=*`, `--allow-credits`, `--no-credits`, `--pdd-help`) in forwarded args before `--` | `agy`'s stderr plus one line `Hint: put <flag> right after pdd agy, before agy flags.` (`--account <label>` for `--account`/`--account=*`, never echoing the value) | Returns `agy`'s exit code after normal session cleanup |

## Checks on a real machine

**Each check runs the real `pdd-agy` binary with real local sockets, real temp directories, and a local loopback gateway stub.**

1. Intercepted calls to `daily-cloudcode-pa.googleapis.com`, `cloudcode-pa.googleapis.com`, and `www.googleapis.com` with `Authorization: Bearer pdd-agy-placeholder` replace auth headers, forward query strings, and never follow redirects; `oauth2.googleapis.com` `POST /token` returns the local placeholder token only when its body sets `refresh_token` to `pdd-agy-placeholder`; third-party `oauth2.googleapis.com` and `www.googleapis.com` calls forward directly upstream without leaking the gateway grant; pre-existing non-Antigravity `NO_PROXY`/`no_proxy` entries are preserved while managed-host bypasses and `*` are stripped; telemetry hosts return `403`; other HTTPS hosts blind-tunnel with no TLS interception.
2. Two concurrent unpinned `pdd agy` runs share one valid lease and both succeed; when a gateway returns `429` or a low-credit stream, the shared lease invalidates and the next run rotates to a fresh seat.
3. A pinned `pdd agy --account LABEL` run stays isolated from shared leases and never rotates.
4. A nested `pdd agy` or `pdd accounts` invocation inside an active session resolves the verified canonical `personal_home` from `session.json`.
5. Session folders have mode `0700`, token and `session.json` files have mode `0600`, and no token string appears in `stderr` on error.
6. Killing the launcher mid-session still triggers the cleanup worker to remove the session directory and release the lease; restarting sweeps dead `session-*` and zero-PID `lease-*` directories without touching live sessions or symlinks.
7. With the XDG variables missing or blank, the child receives the four personal defaults and uses its session `.gemini` directory. With explicit non-blank values, the child receives those values verbatim. Git can still read relative includes from a single global configuration and keeps its usual precedence when both files exist.
8. Running `pdd agy --conversation c-42 --account team-a` when `agy` exits non-zero prints `Hint: put --account <label> right after pdd agy, before agy flags.` on `stderr` without echoing `team-a`; running with exit `0`, leading `--account team-a`, or `-- --account team-a` prints no hint.
9. `~/.gemini/oauth_creds.json` is never linked into the isolated session `.gemini` folder, neither directly nor through an indirect symlink under `~/.gemini` whose resolved target points to `~/.gemini/oauth_creds.json`; and the background heartbeat updates `expires_at` on HTTP `200` and immediately stops and invalidates the local shared lease on HTTP `401` or `403`.

## Reopen an Antigravity conversation in Herdr

**An Antigravity pane started through PDD offers Herdr the command to resume its conversation through PDD.** With a Herdr pane environment, an explicit `--conversation` with an ID supplies the conversation at launch. Otherwise a new ID for the current workspace comes from changes in the isolated session's resume index. An unchanged index entry from the personal home supplies no ID. Reporting uses the pane environment captured by the launcher and leaves personal and isolated hook settings untouched. The report uses the [Herdr resume socket](herdr-resume-socket.prompt.md#a-pane-is-ready-to-restore).
