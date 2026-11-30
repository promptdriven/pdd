# Language-agnostic code transports

Own `src/core/code-transports.mjs`. Execute Story scenario steps against compiled code in any language over standard `cli`, `http`, and `mcp` transports using `shell: false`, exact-`BigInt` JSON preservation, and guaranteed subprocess cleanup.

## Domain decisions

- **CLI transport (`runCliStep`).** Spawn validated argv directly with `shell: false`, appending string `input.argv` and passing optional UTF-8 `input.stdin` (default empty), with a 10-minute default timeout and 10 MiB output cap. Return `{ exit_code, stdout, stderr }` on completion or `{ not_run, transport_error: 'spawn-error' }` on launch failure, signal, or timeout.
- **HTTP transport (`createHttpSession`, `buildHttpRequest`, `runHttpStep`).**
  - Managed servers (`binding.command`): reserve a free loopback TCP port on `127.0.0.1`, substitute `{port}` / `{PORT}` in argv words, set `PORT` and `HOST=127.0.0.1` in child env, spawn with `shell: false`, and wait until `binding.ready` returns HTTP `200..399` (or TCP connect succeeds when `ready` is omitted). Always stop the server (`SIGTERM`, escalating to `SIGKILL`) in `close()`.
  - Pre-running servers (`binding.url`): target `binding.url` directly without spawning or killing any process.
  - Request mapping: build outbound HTTP requests from step `input` (`method`, `path`, `params`, `query`, `headers`, `body`) plus optional route declaration (`HTTP VERB /path/:param` on `entry.input_schema.title`). Serialize non-string JSON request bodies with `stringifyScenarioJson` so exact `BigInt` values survive intact.
  - Response grading: read up to 10 MiB UTF-8 response bodies, lowercase response header names, parse JSON responses (`application/json` or `+json`) with `parseScenarioJson` for exact `BigInt` preservation (empty JSON body → `null`, non-JSON body → raw string), and return `{ status, headers, body }`. Transport/connection/timeout errors return `{ not_run, transport_error: 'transport-http-error' }`.
- **MCP transport (`createMcpSession`, `runMcpStep`).**
  - Spawn the MCP server with `shell: false` over stdio newline-delimited JSON-RPC 2.0.
  - Perform `initialize` (with `protocolVersion`, `capabilities: {}`, `clientInfo`) and `notifications/initialized` once per session before invoking `tools/call`.
  - Resolve tool name from `input.tool` / `input.name` (when `input.arguments` is a plain object), else `binding.tool ?? step.operation` with `arguments: input`. Serialize with `stringifyScenarioJson` and parse responses with `parseScenarioJson` for exact `BigInt` preservation.
  - Return JSON-RPC `result` as `{ result }` or JSON-RPC `error` as `{ error: { code, message, data? } }`. When `result.isError === true` and the step expects an error, surface structured `{ error }`. Transport/startup/timeout errors return `{ not_run, transport_error: 'transport-mcp-error' }`. Always close stdin and terminate the child process in `close()`.

## Public contract

- `runCliStep({ words, input, cwd, env, timeoutMs }, { spawn })` (sync) → `{ exit_code, stdout, stderr }` or `{ not_run, transport_error? }`.
- `parseHttpRouteTitle(title)` → `{ method, path } | null`.
- `buildHttpRequest(input, { entry, baseUrl, defaultHeaders })` → `{ ok: true, method, url, headers, body }` or `{ ok: false, reason }`.
- `createHttpSession(binding, { cwd, env, spawn })` (async) → `{ baseUrl, invoke(step, { entry }), close() }` or throws/returns startup error cleanly via `{ ok: false, not_run, transport_error }`.
- `createMcpSession(binding, { cwd, env, spawn })` (async) → `{ invoke(step), close() }` or `{ ok: false, not_run, transport_error }`.
- `isTransportOrHarnessError(result)` → boolean classifying `not_run`, `transport_error`, and harness/infra error codes (`door-*`, `transport-*`, `unbound-port`, `unknown-sim-port`, `fixture-lookup-miss`, `missing-fixture-case`, `spawn-error`).

## Dependencies

- [Code target binding resolver](code-binding.prompt.md) supplies normalized `cli`, `http`, and `mcp` bindings. Exact-integer JSON helpers (`parseScenarioJson`, `stringifyScenarioJson`) are imported via `src/runtime-seam.mjs`.
