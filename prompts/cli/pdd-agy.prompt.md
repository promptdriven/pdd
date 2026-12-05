---
kind: native-only
reason: The launcher uses native subprocess signals, private filesystem state, TLS certificates, CONNECT sockets, and streaming HTTP.
---

# pdd-agy

Own the native `pdd-agy` binary, its session and proxy modules, and the npm launcher. Run the stock Antigravity CLI with a revocable Cloud account grant with private sign-in state and shared personal data directories.

## Dependencies

- [Accounts enrollment and status](accounts-cli.prompt.md)
- [Cloud account leasing and environment](login-pool.prompt.md)

## Boundary and runtime contract

- `pdd-agy [AGY_ARGS...]` forwards provider arguments, in order, with inherited stdio and exit status. Leading `--pdd-help` prints wrapper help without Cloud I/O. Leading `--account LABEL` requests a pinned lease with rotation disabled. The npm launcher delegates through `runNativeOrJs`. Its JS fallback prints `pdd-agy needs the native pdd binary` to stderr and exits 1.
- Request `POST /v1/accounts/lease` using the shared client and an `agy` provider. A usable reply has `state: "leased"`, a `lease` with string `lease_id`, `gateway_bearer_token` (a `pddg_` grant), `agy_gateway_url`, `expires_at` (UTC RFC3339) and `delivery_mode: "gateway_grant"`. Normalize the gateway URL to the route prefix. An optional account email supplies the placeholder identity. A pinned launch has a private lease. Concurrent unpinned launches reuse a live lease under a filesystem lock with process references and shared heartbeat. Revoke after the last reference exits.
- A launch has a private 0700 directory, an isolated HOME and XDG directories, and the public certificate of an ephemeral CA. Keep its private key in memory. Stage a mode 0600 plaintext JSON token with `auth_method: "consumer"`, `id_token_email` (string), and `token` containing `access_token: "pdd-agy-placeholder"`, `refresh_token: ""`, `token_type: "Bearer"`, and a far-future RFC3339 `expiry`. When the lease supplies no email, use the local placeholder `agy@pdd.invalid` so Antigravity can initialize its Models & Quota panel. The placeholder does not identify a Google account or affect the gateway's authorization. The CA key and grant never enter the child environment. Keep the personal OAuth file and sign-in cache outside the session profile.
- Link the session's Antigravity CLI and Antigravity conversations, pre-compaction history, brain and skill directories to their personal counterparts. Share the Gemini skill directories the same way. If the CLI profile has a legacy `cascade` directory and lacks `conversations`, migrate it with an in-place rename before linking. When both exist, use `conversations` and leave the legacy directory intact. Never expose a separate `cascade` link in the session, since agy can rename it over the `conversations` link. Create missing personal data directories so new files land directly in the personal profile. Skip source paths with symlink or non-directory components. Do not enumerate, copy or merge the contents of linked directories.
- Keep private copies of the fixed settings, MCP configuration and onboarding JSON files that Antigravity can replace atomically. Stage the CLI settings and `cache/onboarding.json`, plus `mcp_config.json` in `.gemini/antigravity-cli`, `.gemini/antigravity` and `.gemini/config`. Skip source or session paths that are symlinked or non-regular. Merge changes and deletions after the child exits only if the personal file still matches its opening contents. Preserve completed local onboarding flags if the session clears them.
- Make the caller's Git global config, Git and GitHub CLI XDG config, SSH files, npm user config and cache, and Cargo and rustup homes available through links to existing entries. Respect caller-supplied tool overrides and the caller's XDG config location for Git and GitHub CLI. When Git has a single default global config file, use its original path so relative includes resolve there. Keep the session HOME and XDG paths private for Antigravity. Continue stripping injected Cloud and GitHub token environment variables. GitHub CLI may read its own on-disk login.
- Set both cases of HTTPS proxy to the loopback listener using per-session HTTP Basic proxy credentials (a local-only random capability), clear both cases of no-proxy, and set `AGY_CA_CERT` and `AGY_CLI_FORCE_FILE_TOKEN_STORAGE=true`. Remove ADC, API-key, data-dir and alternate gateway environment overrides. Use the caller's injected Cloud account credentials only in the wrapper.
- The loopback HTTP endpoint requires its random proxy credentials before accepting CONNECT with an explicit hostname and port. Return 407 for missing or incorrect credentials. Never forward these credentials. Intercept TLS on 443 only for `daily-cloudcode-pa.googleapis.com`, `cloudcode-pa.googleapis.com`, and `www.googleapis.com`. Forward the origin path and query, method, and streamed body to the fixed lease route `/v1/agy-gateway/{lease_id}/{host}{path}`. Replace authorization with the lease grant and omit proxy/hop-by-hop headers. Stream status, safe headers and body to the child. Never follow upstream redirects with the grant.
- Terminate TLS for `oauth2.googleapis.com` and answer `POST /token` locally with the placeholder token, bearer type and 3600-second lifetime. Reject other requests to that host. Block telemetry and auto-updater CONNECT requests with an empty 403. Tunnel other destinations as bytes with no grant and no TLS termination.

## Failure behavior

- Invalid lease, local profile setup, CA creation or proxy startup errors fail before launching agy. Release any newly unused lease on failure. Do not include token material in errors.
- Termination and child crashes tear down the proxy and remove the session directory, including private key and token. A separate cleanup process observes wrapper exit so abrupt wrapper death also releases its lease reference. On Unix the native wrapper watches the npm launcher and cleans up if it disappears. On Linux the agy child also receives a parent-death signal. If the separate cleanup process exits early, clean up inline. Use Cloud expiry when release is unavailable. Log the first listener accept error promptly and subsequent errors at most once per five seconds per listener. Continue accepting after a short backoff even when logging is suppressed.
- Preserve Codex and Claude behavior and their existing lease files.

## Real-host verification

- Exercise the packaged native launcher with real agy and a disposable HOME. Compare startup with and without a large synthetic conversation history. Verify immediate writes to personal conversations, old chat visibility, quota, concurrent sessions, normal Git and GitHub CLI configuration, private login, and cleanup. Run fake gateways only with synthetic credentials.
- Native tests check header replacement, query forwarding, local refresh, blocked hosts, blind tunneling, concurrent shared leases, permission modes and child/parent cleanup. Enrollment checks use the separate Accounts entry point.
