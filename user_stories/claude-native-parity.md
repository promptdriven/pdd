# Keep pdd claude behavior aligned with native Claude Code

As a developer running Claude Code `v2.1.349` through `pdd claude`, I want root-origin gateway routing, `--bare` auth, clean JSON output, full OAuth enrollment, and live heartbeat continuity, so that native Claude workflows work without leaking tokens or wiping my personal Keychain.

## Acceptance criteria

1. **standard-oauth-and-guards** Launching `pdd claude --model sonnet --effort high` on seat `"glt-claude2"` owned by `"alice"` routes to `leased`, picks `auth_env_mode: "oauth_token"`, populates root-origin `ANTHROPIC_BASE_URL`, `CLAUDE_CODE_API_BASE_URL`, and `CLAUDE_CODE_GB_BASE_URL` plus `CLAUDE_CODE_ENDPOINT_SERVES_WEB_SEARCH: "1"`, `CLAUDE_CODE_RATE_LIMIT_TIER: "default_claude_max_20x"`, `PDD_ACTIVE_SEAT: "glt-claude2"`, `PDD_ACTIVE_ACCOUNT_OWNER: "alice"`, `DISABLE_LOGIN_COMMAND: "1"`, and `DISABLE_LOGOUT_COMMAND: "1"`, omits `CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY`, sets `CLAUDE_CODE_OAUTH_TOKEN` with blank `ANTHROPIC_API_KEY`, and scrubs all `11` modern conflicting Claude env variables.
2. **bare-api-key-and-json-preservation** Launching `pdd claude --bare -p "ping" --output-format json` with `inject_effort_opt_in: false` and no seat owner selects `auth_env_mode: "api_key"`, puts the grant in `ANTHROPIC_API_KEY` without `CLAUDE_CODE_OAUTH_TOKEN`, omits `CLAUDE_CODE_ENABLE_GATEWAY_MODEL_DISCOVERY` and `PDD_ACTIVE_ACCOUNT_OWNER`, keeps `mutate_json_stdout: false`, and preserves `keep_heartbeat_alive: true` even when Window 2 replaces `v2/lease.json`.
3. **opt-in-effort-json-mutation** Launching `pdd claude -p "ping" --output-format json` with `inject_effort_opt_in: true` enables `mutate_json_stdout: true`.
4. **v2-subcommand-routing** `pdd claude auth status` routes to `auth_status_pdd`, `pdd claude accept-program` routes to `offline_passthrough`, `pdd claude --rc` and `pdd claude --allow-account-switch --cloud` route to `leased`, and `pdd claude --bg` returns `refuse_detached`.
5. **full-oauth-and-setup-token-enrollment** `classify_claude_enrollment` accepts `full_oauth` with a refresh token, scopes, subscription type, and rate-limit tier (`inference_only: false`), accepts legacy `setup_token` (`inference_only: true`, `has_refresh_token: false`), and rejects blank access tokens (`missing_access_token`) or `full_oauth` without a refresh token (`missing_refresh_token`).

## Rules to check

- `--bare` launches must never set `CLAUDE_CODE_OAUTH_TOKEN`, and default `--output-format json` runs must never mutate stdout (`mutate_json_stdout: false`). Forbidden: leaving `DISABLE_LOGOUT_COMMAND` unset on leased runs or stopping Window 1's heartbeat when Window 2 replaces `v2/lease.json`.
