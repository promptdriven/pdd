# Coding-agent timing telemetry preferences

Controls the persisted coding-agent timing sync opt-out in `~/.pdd/telemetry.json` and syncs account-level preferences with PDD Cloud via `pdd telemetry status`, `pdd telemetry on`, and `pdd telemetry off`.

Timing sync stays on by default so people see active prompt and code time per repository without setup, while opting out must be one command that works even offline and never leaves local coding-agent logs being read unexpectedly.

**In short**
- Starts when a person runs `pdd telemetry [status|on|off] [--json]`, answers the telemetry privacy choice during `pdd setup`, or when `pdd test` checks whether agent timing sync is enabled.
- Limits: local preference lives in `~/.pdd/telemetry.json` with mode `0600`, symlinks are refused on write and ignored on read, and `cloud.request` only sends the GitHub token to `https://` or loopback `http://` with zero redirects.
- When cloud sync fails or the person is signed out: the local setting still succeeds with exit `0`, never leaks tokens, and reports cloud status clearly.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/telemetry](../../.pdd/cards/cli/telemetry.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolve_telemetry_setting` | `{ env, file_text?: text, file_is_symlink?: bool }` | `{ enabled: bool, source: "env" \| "file" \| "default", file_enabled?: bool, env_override: bool }` | — | — |
| `apply_telemetry_preference` | `{ enabled: bool, env, home: path, token?: text, only_if_unset?: bool, sync_cloud?: bool }` | `{ preserved_existing: bool, local_enabled: bool, resolved: object, cloud: object }` | `write_error` | `fs.read`, `fs.write`, `telemetry.resolve_telemetry_setting`, `cloud.request` |
| `run_telemetry_command` | `{ action: "status" \| "on" \| "off", json?: bool, env, home: path, token?: text }` | `{ exit_code: int, stdout: text, stderr: text }` | — | `fs.read`, `telemetry.resolve_telemetry_setting`, `telemetry.apply_telemetry_preference`, `cloud.request` |

## External ports

- `fs.read`
- `fs.write`
- `cloud.request`

## Dependencies

- [CliConfig](../../contracts/cli.md#cliconfig)

</details>

## Opting out and re-enabling with Maya

Maya runs `pdd telemetry status` in her terminal. No `~/.pdd/telemetry.json` file exists and `PDD_TELEMETRY` is unset, so the CLI queries `GET https://accounts.promptdriven.ai/v2/runtime/telemetry-preferences` with her GitHub token, prints `Coding-agent timing sync: on`, shows local default and cloud status `on`, prints `Only active time numbers are shared — never code, prompt text, or file names.`, and exits `0`. Next she runs `pdd telemetry off`. The CLI writes `{"enabled":false}\n` atomically to `~/.pdd/telemetry.json` with mode `0600`, calls `PUT https://accounts.promptdriven.ai/v2/runtime/telemetry-preferences` with `{"agent_timing_opt_out": true}`, confirms both local save and cloud sync, and exits `0`. Later she runs `pdd telemetry on`, which writes `{"enabled":true}\n` locally and syncs `{"agent_timing_opt_out": false}` to PDD Cloud. **Every opt-out write takes effect immediately for future `pdd test` runs, even when PDD Cloud is unreachable or the caller is signed out.**

## Resolving precedence and privacy defaults

### `resolve_telemetry_setting`

Computes whether coding-agent timing sync is enabled from the `PDD_TELEMETRY` environment variable and the persisted `~/.pdd/telemetry.json` file.

**Explicit `PDD_TELEMETRY` always overrides the persisted file for that invocation, and missing or unreadable files default to enabled.**

```mermaid
flowchart TD
  A["Read PDD_TELEMETRY env"] --> B{"Env disables sync?"}
  B -- Yes --> OffEnv["Return off from env"]
  B -- No --> C{"Env enables sync?"}
  C -- Yes --> OnEnv["Return on from env"]
  C -- No --> D{"Regular file valid?"}
  D -- No --> Def["Return on by default"]
  D -- Yes --> FileVal["Return file enabled value"]
```

Check these rules from top to bottom:

1. Parse `file_enabled` first when `file_is_symlink` is not `true` and `file_text` is a valid JSON object whose `"enabled"` field is a strict JSON boolean (`true` or `false`). Otherwise leave `file_enabled` omitted.
2. Read `PDD_TELEMETRY` from `env` (trimmed, ASCII case-insensitive):
   - `0`, `false`, `off`, or `no` → `{ enabled: false, source: "env", file_enabled?, env_override: true }`
   - `1`, `true`, `on`, or `yes` → `{ enabled: true, source: "env", file_enabled?, env_override: true }`
3. When `PDD_TELEMETRY` is absent, empty, or another value:
   - If `file_enabled` is `false` → `{ enabled: false, source: "file", file_enabled: false, env_override: false }`
   - If `file_enabled` is `true` → `{ enabled: true, source: "file", file_enabled: true, env_override: false }`
   - Otherwise (missing file, symlinked file, malformed JSON, or non-boolean `"enabled"`) → `{ enabled: true, source: "default", env_override: false }`

For example: when `~/.pdd/telemetry.json` contains `{"enabled": false}` and `PDD_TELEMETRY=1`, `resolve_telemetry_setting` returns `{ enabled: true, source: "env", file_enabled: false, env_override: true }`.

## Running telemetry commands

### `apply_telemetry_preference`

Persists `{"enabled":true}\n` or `{"enabled":false}\n` to `<home>/.pdd/telemetry.json` (mode `0600`) under an exclusive advisory lock (`<home>/.pdd/telemetry.json.lock`) and optionally syncs `{"agent_timing_opt_out": !enabled}` to PDD Cloud when signed in, shared by `pdd telemetry on|off` and the interactive privacy choice in `pdd setup`.

**Local file writes acquire an exclusive lock, refuse symlinks fail-closed with `write_error` before touching the network, preserve any concurrently saved preference when `only_if_unset` is `true`, and skip cloud sync when `sync_cloud` is `false` so first-time setup defaults never undo an account-wide opt-out.**

1. Inspect `<home>/.pdd`, `<home>/.pdd/telemetry.json`, and `<home>/.pdd/telemetry.json.lock` via `fs.read` first. If any path is a symlink (`kind: "symlink"`), `<home>/.pdd` is a non-directory file, or `telemetry.json` / `telemetry.json.lock` is a directory, fail closed immediately with `write_error` without calling `fs.write` or `cloud.request`.
2. Acquire the exclusive advisory lock on `<home>/.pdd/telemetry.json.lock` (mode `0600`, no symlinks) and re-read `<home>/.pdd/telemetry.json` under the lock:
   - When `only_if_unset` is `true` and `<home>/.pdd/telemetry.json` already contains a valid boolean `"enabled"` value, write nothing, release the lock, make zero `cloud.request` calls, and return `{ preserved_existing: true, local_enabled: existing_bool, resolved, cloud: { status: "skipped" } }`.
   - Otherwise write `{"enabled":true}\n` (when `enabled` is `true`) or `{"enabled":false}\n` (when `enabled` is `false`) atomically to `<home>/.pdd/telemetry.json` with mode `0600` via `fs.write` (storing a file record `{ kind: "file", owned_by_user: true, mode: 384, content }` when `fs.write` takes `{ path, file }`, or raw text when it takes `{ path, content }`) and release the lock before any network I/O.
3. Resolve the effective local setting via `resolve_telemetry_setting` using the newly written JSON and `env`.
4. When `sync_cloud` is `false`, make zero `cloud.request` calls and set `cloud = { status: "skipped" }`. Otherwise (`sync_cloud` omitted or `true`), when `token` is non-empty after trimming and the cloud endpoint (`PDD_ACCOUNTS_URL`, else `PDD_BYOK_API_URL`, else `https://accounts.promptdriven.ai`, allowing only `https://` or loopback `http://` without credentials, query, or fragment) is safe, call `cloud.request` with `method: "PUT"`, `url: "<endpoint>/v2/runtime/telemetry-preferences"`, `token`, and `body: { "agent_timing_opt_out": !enabled }` (redirects disabled):
   - HTTP `200` with JSON `{ "agent_timing_opt_out": bool, "updated_at": text|null }` → `cloud = { status: "synced", agent_timing_opt_out, updated_at }`.
   - Any other status, error, or invalid JSON → `cloud = { status: "unavailable" }`.
   - Absent/blank `token` → `cloud = { status: "signed_out" }` with zero `cloud.request` calls.
   - Unsafe endpoint → `cloud = { status: "unsafe_endpoint" }` with zero `cloud.request` calls.
5. Return `{ preserved_existing: false, local_enabled: enabled, resolved, cloud }`.

It says no when:

- `<home>/.pdd`, `<home>/.pdd/telemetry.json`, or `<home>/.pdd/telemetry.json.lock` is a symlink, a non-regular target, cannot be locked, or cannot be written → `write_error`

For example: calling `apply_telemetry_preference` with `{ enabled: true, env: {}, home: "maya", token: "gho_tok", only_if_unset: true, sync_cloud: false }` when `<home>/.pdd/telemetry.json` already holds `{"enabled":false}\n` writes nothing, makes `0` `cloud.request` calls, and returns `{ preserved_existing: true, local_enabled: false, resolved: { enabled: false, source: "file", file_enabled: false, env_override: false }, cloud: { status: "skipped" } }`.

### `run_telemetry_command`

Executes `pdd telemetry status`, `pdd telemetry on`, or `pdd telemetry off` (with optional `json: true`) and returns `{ exit_code, stdout, stderr }` where non-empty outputs end with `\n`.

**Local file writes refuse symlinks and fail closed with exit `1`, while cloud sync failures stay fail-open after saving locally so offline opt-out never breaks.**

The local preference file is `<home>/.pdd/telemetry.json`. The privacy summary line is always `Only active time numbers are shared — never code, prompt text, or file names.`

The cloud base URL is `PDD_ACCOUNTS_URL`, else `PDD_BYOK_API_URL`, else `https://accounts.promptdriven.ai`, trimmed of trailing `/`. Plain `http://` is allowed only for loopback (`127.0.0.1`, `localhost`, `[::1]`); any embedded credentials, query, fragment, or non-loopback `http://` is unsafe (`cloud.status = "unsafe_endpoint"`) and makes zero `cloud.request` calls. The cloud URL is `<endpoint>/v2/runtime/telemetry-preferences` with `Authorization: Bearer <token>` and redirects disabled. `cloud.request` takes `{ method: "GET", url, token }` for status reads and `{ method: "PUT", url, token, body: { agent_timing_opt_out: true | false } }` for updates. When `token` is absent or blank after trimming, `cloud.status = "signed_out"` and zero `cloud.request` calls are made.

- **`action: "off"`:**
  1. Write `{"enabled":false}\n` to `<home>/.pdd/telemetry.json` with mode `0600` via `fs.write` (refusing symlinks; a write error prints one line to `stderr`, leaves `stdout` empty, and exits `1` without calling `cloud.request`).
  2. Resolve effective local setting with `resolve_telemetry_setting` using the newly written `{"enabled":false}`.
  3. When `token` is non-empty and the endpoint is safe, call `cloud.request` with `method: "PUT"`, `url: "<endpoint>/v2/runtime/telemetry-preferences"`, `token`, and `body: { "agent_timing_opt_out": true }`.
     - HTTP `200` with JSON `{ "agent_timing_opt_out": bool, "updated_at": text|null }` → `cloud = { status: "synced", agent_timing_opt_out, updated_at }`.
     - Any other status, error, or invalid JSON → `cloud = { status: "unavailable" }`.
  4. Exit `0` with empty `stderr`.
     - Plain text (`json` false/omitted): prints `Coding-agent timing sync: off`, an optional env-override note when `env_override` is `true` and `enabled` is `true`, `Saved locally in ~/.pdd/telemetry.json.`, one cloud line (`Synced to PDD Cloud (account opt-out saved).`, `PDD Cloud: signed out (local opt-out saved; run gh auth login to sync across machines).`, or `PDD Cloud: unavailable (local opt-out saved; retry later or toggle on the website).`), and the privacy summary line.
     - JSON (`json: true`): prints one JSON object `{ ok: true, action: "off", enabled, local_enabled: false, source, env_override, cloud, privacy_summary }` followed by `\n`.
- **`action: "on"`:**
  1. Write `{"enabled":true}\n` to `<home>/.pdd/telemetry.json` with mode `0600` via `fs.write` (refusing symlinks; a write error exits `1` on `stderr` without calling `cloud.request`).
  2. Resolve effective local setting with `resolve_telemetry_setting` using the newly written `{"enabled":true}`.
  3. When `token` is non-empty and the endpoint is safe, call `cloud.request` with `method: "PUT"`, `url: "<endpoint>/v2/runtime/telemetry-preferences"`, `token`, and `body: { "agent_timing_opt_out": false }`.
     - HTTP `200` with valid JSON → `cloud = { status: "synced", agent_timing_opt_out, updated_at }`.
     - Otherwise → `cloud = { status: "unavailable" }`.
  4. Exit `0` with empty `stderr`.
     - Plain text: prints `Coding-agent timing sync: on`, an optional env-override note when `env_override` is `true` and `enabled` is `false`, `Saved locally in ~/.pdd/telemetry.json.`, one cloud line (`Synced to PDD Cloud (account timing sync enabled).`, `PDD Cloud: signed out (local setting saved; run gh auth login to sync across machines).`, or `PDD Cloud: unavailable (local setting saved; retry later or toggle on the website).`), and the privacy summary line.
     - JSON (`json: true`): prints `{ ok: true, action: "on", enabled, local_enabled: true, source, env_override, cloud, privacy_summary }` followed by `\n`.
- **`action: "status"`:**
  1. Read `<home>/.pdd/telemetry.json` via `fs.read` (ignoring missing files and symlinks) and call `resolve_telemetry_setting`.
  2. When `token` is non-empty and the endpoint is safe, call `cloud.request` with `method: "GET"`, `url: "<endpoint>/v2/runtime/telemetry-preferences"`, and `token`.
     - HTTP `200` with JSON `{ "agent_timing_opt_out": false, "updated_at": ... }` → `cloud = { status: "on", agent_timing_opt_out: false, updated_at }`.
     - HTTP `200` with JSON `{ "agent_timing_opt_out": true, "updated_at": ... }` → `cloud = { status: "off", agent_timing_opt_out: true, updated_at }`.
     - Any error or non-200 response → `cloud = { status: "unavailable" }`.
  3. `local_enabled` is `file_enabled` when present, else `true`. Effective `enabled` is `false` when local resolved `enabled` is `false` or `cloud.status` is `"off"`; otherwise `true`.
  4. Exit `0` with empty `stderr`.
     - Plain text: prints `Coding-agent timing sync: <on|off>`, `  Local: <on|off> (<default|~/.pdd/telemetry.json|overridden by PDD_TELEMETRY env var>)`, `  Cloud: <on|off (opted out on PDD Cloud)|signed out|unavailable>`, and the privacy summary line.
     - JSON (`json: true`): prints `{ ok: true, action: "status", enabled, local_enabled, source, env_override, cloud, privacy_summary }` followed by `\n`.

For example: Maya runs `pdd telemetry off` while signed out (`token` absent). `fs.write` saves `{"enabled":false}\n`, `cloud.request` is called `0` times, `stdout` confirms `Coding-agent timing sync: off` and `PDD Cloud: signed out`, and `exit_code` is `0`.
