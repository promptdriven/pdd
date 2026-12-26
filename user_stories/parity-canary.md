# Daily Stock vs PDD parity canary

As a PDD maintainer protecting CLI parity across `claude`, `codex`, and `agy`, I want an automated parity canary to check model selection, gateway routing and Bucket A safety blocks, idle CPU, sandbox filesystem and offline hygiene, wire chatter budgets, and active-seat visibility, so that regressions open a redacted diff report before users hit them.

## Acceptance criteria

1. **all-six-checks-pass** Evaluating a healthy observation across `claude`, `codex`, and `agy` passes all 6 checks (`ok: true`, `status: "pass"`, `exit_code: 0`, `passed_count: 6`, `failed_count: 0`) and renders a Markdown report with `should_open_issue: false` and `issue_title: "Parity Canary Passed (6/6)"`.
2. **catch-model-drop** When `pdd-claude` drops default model from `"Opus 5.6"` to `"Sonnet 5.6"` with `lease_rate_limit_tier: null` on a paid tier and omits `"Opus 5.6"` from `wrapped_models`, `model_parity` fails with `default_model_mismatch`, `latest_model_missing_from_picker`, and `missing_rate_limit_tier`, setting `ok: false` and `exit_code: 1`.
3. **enforce-gateway-and-bucket-a** When an allowed route returns HTTP `403`, `405`, or `502` or any required Bucket A safety probe (`create_api_key`, `delete_account`, `logout_revoke`) fails to return `403`, `gateway_status_and_bucket_a` fails with `unexpected_gateway_status` and `bucket_a_block_bypassed`.
4. **catch-idle-cpu-and-hygiene** When idle `pdd agy` CPU reaches `0.5%` or above, or sandbox checks find broken rollout paths, split-brain locks, leftover Claude `settings-*.json`, leaked `pane-*` dirs, or `--version` taking `150` ms or making Cloud calls, `idle_cpu` and `filesystem_and_offline_hygiene` fail with their exact codes.
5. **enforce-chatter-and-accounts** When `GET /v1/accounts` is uncompressed and over `16384` bytes, `fetchConfig` or `/codex/models` duplicates, outbound Claude `POST /v1/messages` omits gzip, or `pdd accounts` conflates active and default seats or `whoami` disagrees, `wire_chatter_budget` and `accounts_live_seat_visibility` fail with their exact codes.
6. **redact-secrets-in-report** Rendering a failing canary report sets `should_open_issue: true`, includes the failed check IDs in `issue_title` and Markdown diagnostics, and replaces any leaked tokens (`pddg_`, `gho_`, `sk-`, `Bearer`, JWTs) with `[REDACTED]` in both `json_report` and `markdown`.

## Rules to check

- Every Bucket A safety block (`create_api_key`, `delete_account`, `logout_revoke`) must return HTTP `403`. Forbidden: passing when a Bucket A probe is missing or returns `200`, or emitting raw credentials in JSON or Markdown reports.
