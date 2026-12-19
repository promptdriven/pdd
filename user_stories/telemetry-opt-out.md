# Manage coding-agent timing telemetry opt-out

As a developer using `pdd test`, I want `pdd telemetry status`, `pdd telemetry off`, and `pdd telemetry on` to control local and PDD Cloud coding-agent timing sync, so that timing sync stays on by default while opting out is one command that works even offline.

## Acceptance criteria

1. **default-on-status** `pdd telemetry status` defaults to `on` when no `~/.pdd/telemetry.json` file exists and `PDD_TELEMETRY` is unset, prints `Coding-agent timing sync: on` and `Only active time numbers are shared — never code, prompt text, or file names.`, and exits with code 0.
2. **off-persists-and-syncs-cloud** `pdd telemetry off` writes `{"enabled":false}` to `~/.pdd/telemetry.json`, sends `PUT /v2/runtime/telemetry-preferences` with `{"agent_timing_opt_out": true}` when signed in, confirms both local save and cloud sync, and exits with code 0.
3. **off-works-offline-without-token** `pdd telemetry off` when signed out (`token` absent) still saves `{"enabled":false}` locally, makes zero network calls, reports PDD Cloud signed out, and exits with code 0.
4. **on-reenables-and-syncs-cloud** `pdd telemetry on` writes `{"enabled":true}` to `~/.pdd/telemetry.json`, sends `PUT /v2/runtime/telemetry-preferences` with `{"agent_timing_opt_out": false}` when signed in, confirms both local save and cloud sync, and exits with code 0.
5. **env-precedence-overrides-file** `PDD_TELEMETRY=0` disables sync even when `~/.pdd/telemetry.json` has `{"enabled": true}`, and `PDD_TELEMETRY=1` enables sync for that invocation even when `~/.pdd/telemetry.json` has `{"enabled": false}`.
6. **sync-respects-local-and-server-opt-out** `sync_agent_turns` returns `skipped` with zero log scans and zero HTTP calls when `~/.pdd/telemetry.json` has `{"enabled": false}`, and quietly returns `skipped` with zero state writes when PDD Cloud answers HTTP 200 with `{"ok": true, "accepted": 0, "opted_out": true}`.

## Rules to check

- Opting out locally guarantees zero coding-agent log reads and zero HTTP requests during `pdd test`. Forbidden: calling `http.post` or `fs.write` when opted out locally or when PDD Cloud returns `opted_out: true`.
- Offline or signed-out `pdd telemetry off` never fails or contacts PDD Cloud. Forbidden: calling `cloud.request` without a token or exiting nonzero when PDD Cloud is unreachable.
