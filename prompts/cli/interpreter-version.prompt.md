# Detailed interpreter version

Reports the local PDD CLI version alongside the hosted interpreter revision, optional service revision, and supported format IDs from one bounded metadata request. Keeps local version reporting available with exit code `0` whenever the interpreter cannot be read.

## Dependencies

- [Runtime seam](runtime-seam.prompt.md#public-contract): required native generation and verification context for `runtimeOrigin(env)`. Runtime execution receives its value via `origin.resolve`; this adapter catches rejection without owning address policy.
- Native defaults use Node child-process and abortable fetch behind the injected callbacks. Runtime resources bind those same callbacks; no host process or live service runs in scenarios.

## Domain decisions

### Single-shot metadata read

```mermaid
flowchart TD
  A["Resolve origin"] --> B{"Valid?"}
  B -- "No" --> U["Finish unknown"]
  B -- "Yes" --> C["Read gh token"]
  C --> D{"Non-empty?"}
  D -- "No" --> U
  D -- "Yes" --> E["GET version metadata"]
  E --> F{"Valid JSON and engine revision?"}
  F -- "No" --> U
  F -- "Yes" --> G["Format version lines"]
```

- `version` is the CLI's already validated package version. Native `env` is the full invocation environment; the Runtime `env` schema is its closed fixture projection, not a native filter. Behavioral refinement permits this module and callbacks without changing any existing signature or version output.
- **Origin:** Call `ports.resolveOrigin({env: addressEnv})` once (`addressEnv` holds only `PDD_RUNTIME_URL` when present). Default adapts `runtimeOrigin(env)` to `{valid, origin}`, catching rejection as `{valid: false, origin: ""}`, with no extra address setting or default. Invalid origin finishes unknown before reading a token.
- **Token:** Call `ports.readToken({timeoutMs: 2000})` once. Its default runs only `gh auth token` with full native env, ignores stdin, captures both streams, and returns whitespace-trimmed stdout as `{token}`, else `{token: ""}`.
- Never run login, account lookup, or auth-status; keep tokens in memory and request headers only. A missing, empty, or failed token finishes unknown with no network call.
- **Metadata:** Call `ports.getMetadata({origin, path: "/v1/version", method: "GET", token, timeoutMs: 10000, redirect: "manual"})` once. Default sends an `Authorization` Bearer header via injected fetch using address-owner TLS/origin policy, bounds request and body read to 10 seconds, and returns UTF-8 `{status, body}`.
- Abort timed-out work; never follow redirects, retry, upload source, write state, start lint/check/Try jobs, query a model, or make an AI call. Any callback throw, network error, timeout, non-200 status, invalid or non-object JSON, or missing/malformed `engine_sha` finishes unknown. Never print raw server prose or errors.

### Output lines and format rules

- Every outcome returns `exit_code: 0` and `stderr: ""`; every written line ends with one newline. Begin `stdout` with `PDD CLI: VERSION` unchanged; unknown appends only `PDD interpreter: unknown`.

| Output line | Source field | Rule |
|---|---|---|
| `PDD interpreter: SHA` | `engine_sha` (required) | Exactly 40 hex digits (`^[a-f0-9]{40}$`, case-insensitive), printed lowercase; never CLI source revision or model name |
| `PDD service: SERVICE_SHA` | `service_sha` (own property, optional) | Omit line when absent; when own property exists, print lowercase 40-hex string if valid, else `unknown` |
| `Interface formats: VALUE` | `formats.interface` | Format-list rule below |
| `Test formats: VALUE` | `formats.test` | Format-list rule below |
| `App-map formats: VALUE` | `formats.app_map` | Format-list rule below |

- **Format-list rule:** Up to 32 strings each matching `^prompt-runtime\.[a-z0-9][a-z0-9._-]{0,127}$` print in received order joined by `, `; an empty list prints `none`; missing or malformed lists print `unknown`.
- Ignore all other metadata (`model`, `api_version`, server messages) so control characters and remote prose never reach terminal output.

## Operations

Owned module: `src/interpreter-version.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `runDetailedVersion` | `{ version, env={} }`, `ports={}` (async) | `{ exit_code, stdout, stderr }` | `runtimeOrigin`, `ports.resolveOrigin`, `ports.readToken`, `ports.getMetadata` | None |

<details><summary>Runtime interface</summary>

```json
{"status":"approved","prose_sha256":"229bd3485e8846267b275e48d2a56aeab22d3dd2560643499a0d0c3561bed7e8","entries":[{"operation":"runDetailedVersion","input_schema":{"type":"object","properties":{"version":{"type":"string"},"env":{"type":"object","properties":{"HOME":{"type":"string"},"PATH":{"type":"string"},"CODEX_HOME":{"type":"string"},"CLAUDE_CONFIG_DIR":{"type":"string"},"PDD_RUNTIME_URL":{"type":"string"}},"required":[],"additionalProperties":false}},"required":["version"],"additionalProperties":false},"result_schema":{"type":"object","properties":{"exit_code":{"type":"integer"},"stdout":{"type":"string"},"stderr":{"type":"string"}},"required":["exit_code","stdout","stderr"],"additionalProperties":false},"errors":[]}],"calls":[],"resources":[{"name":"origin","kind":"port","access":"read","operations":[{"name":"resolve","access":"read","arguments_schema":{"type":"object","properties":{"env":{"type":"object","properties":{"PDD_RUNTIME_URL":{"type":"string"}},"required":[],"additionalProperties":false}},"required":["env"],"additionalProperties":false},"result_schema":{"type":"object","properties":{"valid":{"type":"boolean"},"origin":{"type":"string"}},"required":["valid","origin"],"additionalProperties":false}}]},{"name":"credentials","kind":"port","access":"read","operations":[{"name":"readToken","access":"read","arguments_schema":{"type":"object","properties":{"timeoutMs":{"type":"integer"}},"required":["timeoutMs"],"additionalProperties":false},"result_schema":{"type":"object","properties":{"token":{"type":"string"}},"required":["token"],"additionalProperties":false}}]},{"name":"metadata","kind":"port","access":"read","operations":[{"name":"get","access":"read","arguments_schema":{"type":"object","properties":{"origin":{"type":"string"},"path":{"type":"string"},"method":{"type":"string"},"token":{"type":"string"},"timeoutMs":{"type":"integer"},"redirect":{"type":"string"}},"required":["origin","path","method","token","timeoutMs","redirect"],"additionalProperties":false},"result_schema":{"type":"object","properties":{"status":{"type":"integer"},"body":{"type":"string"}},"required":["status","body"],"additionalProperties":false}}]}],"limits":{"max_steps":12,"max_model_calls":6},"conventions":[]}
```
</details>
