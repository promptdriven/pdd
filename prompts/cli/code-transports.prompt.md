# Language-agnostic code transports

Executes Story scenario steps against compiled code in any language over `cli`, `http`, and `mcp` transports with `shell: false`. Preserves exact `BigInt` JSON values, guarantees subprocess cleanup, and separates transport or harness failures from code behavior.

## Dependencies

- [Code target binding resolver](code-binding.prompt.md) supplies normalized `cli`, `http`, and `mcp` bindings. Exact-integer JSON helpers (`parseScenarioJson`, `stringifyScenarioJson`) are imported via `src/runtime-seam.mjs`.

## Domain decisions

### Transport routing and failure classification

```mermaid
flowchart TD
  S["Step and binding"] --> K{"Target kind?"}
  K -- "CLI" --> C["Spawn argv directly"]
  K -- "HTTP" --> H["Managed or target URL"]
  K -- "MCP" --> M["Stdio JSON-RPC session"]
  C --> E{"Transport or harness error?"}
  H --> E
  M --> E
  E -- "Yes" --> N["Return not run"]
  E -- "No" --> R["Return transport result"]
```

- `isTransportOrHarnessError` returns `true` for any result carrying `not_run`, `transport_error`, or a harness/infra code (`door-*`, `transport-*`, `unbound-port`, `unknown-sim-port`, `fixture-lookup-miss`, `missing-fixture-case`, `spawn-error`).

### CLI transport (`runCliStep`)

- Spawn validated `words` with `shell: false`, appending string `input.argv` and optional UTF-8 `input.stdin` (default empty), with a 10-minute default timeout and 10 MiB output cap.
- Return `{ exit_code, stdout, stderr }`, or `{ not_run, transport_error: 'spawn-error' }` on launch failure, signal, or timeout.

### HTTP transport (`createHttpSession`, `buildHttpRequest`, `runHttpStep`)

- **Managed (`binding.command`):** Reserve a free loopback TCP port on `127.0.0.1`, substitute `{port}`/`{PORT}` in argv words, set `PORT` and `HOST=127.0.0.1` in child env, spawn with `shell: false`, and wait until `binding.ready` returns HTTP `200..399` (or TCP connect when omitted). Stop in `close()` via `SIGTERM` escalating to `SIGKILL`.
- **Pre-running (`binding.url`):** Target `binding.url` directly without spawning or killing processes.
- **Request mapping:** Build requests from `input` (`method`, `path`, `params`, `query`, `headers`, `body`) plus optional route declaration (`HTTP VERB /path/:param` on `entry.input_schema.title`); serialize non-string JSON bodies with `stringifyScenarioJson`.
- **Response grading:** Read up to 10 MiB UTF-8 bodies, lowercase header names, parse JSON (`application/json` or `+json`) with `parseScenarioJson` (empty JSON becomes `null`; non-JSON stays raw string), and return `{ status, headers, body }` or `{ not_run, transport_error: 'transport-http-error' }`.

### MCP transport (`createMcpSession`, `runMcpStep`)

- Spawn with `shell: false` over stdio newline-delimited JSON-RPC 2.0; always close stdin and terminate the child in `close()`.
- Run `initialize` (`protocolVersion`, `capabilities: {}`, `clientInfo`) and `notifications/initialized` once per session before `tools/call`.
- Resolve tool name from `input.tool`/`input.name` when `input.arguments` is a plain object, else `binding.tool`, else `step.operation` with `arguments` set to `input`; serialize and parse with `stringifyScenarioJson`/`parseScenarioJson`.
- Return JSON-RPC `result` as `{ result }` or `error` as `{ error: { code, message, data? } }` (surfacing `{ error }` when `result.isError` is `true` and the step expects an error), or `{ not_run, transport_error: 'transport-mcp-error' }` on transport/startup/timeout failure.

## Operations

Owned module: `src/core/code-transports.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `runCliStep` | `{ words, input, cwd, env, timeoutMs }`, `{ spawn }` (sync) | `{ exit_code, stdout, stderr }` or `{ not_run, transport_error? }` | None | None |
| `parseHttpRouteTitle` | `title` | `{ method, path }` or `null` | None | None |
| `buildHttpRequest` | `input`, `{ entry, baseUrl, defaultHeaders }` | `{ ok: true, method, url, headers, body }` or `{ ok: false, reason }` | `stringifyScenarioJson` | None |
| `createHttpSession` | `binding`, `{ cwd, env, spawn }` (async) | `{ baseUrl, invoke(step, { entry }), close() }` or `{ ok: false, not_run, transport_error }` | `parseScenarioJson`, `stringifyScenarioJson` | Startup error |
| `createMcpSession` | `binding`, `{ cwd, env, spawn }` (async) | `{ invoke(step), close() }` or `{ ok: false, not_run, transport_error }` | `parseScenarioJson`, `stringifyScenarioJson` | None |
| `isTransportOrHarnessError` | `result` | Boolean | None | None |
