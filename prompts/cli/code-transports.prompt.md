# Language-agnostic code transports

Runs compiled Story test steps against real programs in any language over command-line, HTTP, and stdio MCP transports.

Tests must talk to real programs without letting a shell alter arguments, losing large integer digits in JSON, or leaking background server processes. Harness trouble must also stay separate from real program output so comparisons never treat a broken runner as matching code.

**In short**
- Starts when a compiled test runner runs a CLI step, opens a local HTTP or MCP test session, or checks whether a step result came from harness trouble.
- Limits: 10-minute default step timeout and 10 MiB cap on CLI output and HTTP response bodies.
- When it fails: the step is marked not run with a transport code, and any managed server is stopped.

![Inputs, outputs and dependencies of cli/code-transports](../../.pdd/cards/cli/code-transports.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `run_cli_step` | `{ words: text[], input, cwd: text, env, timeout_ms? }` | `{ exit_code?, stdout?, stderr?, not_run?, transport_error? }` | — | `process.spawn` |
| `create_http_session` | `{ binding, cwd: text, env }` | `{ base_url, invoke, close }` | `transport-http-error` | `process.spawn`, `http.request` |
| `create_mcp_session` | `{ binding, cwd: text, env }` | `{ invoke, close }` | `transport-mcp-error` | `process.spawn` |
| `is_transport_or_harness_error` | `{ result }` | `{ is_infra_error: bool }` | — | — |

## External ports

- `process.spawn`
- `http.request`

## Dependencies

- [Code target binding resolver](code-binding.prompt.md)
- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)

</details>

## One test session from start to end

Maya runs compiled Story checks for a Go billing server. First the runner starts a managed HTTP session on `127.0.0.1:41923` with `HOST=127.0.0.1` and `PORT=41923`. It waits until `GET /health` answers `200`. Next it sends `POST /invoices` with the exact 19-digit integer `9007199254740993` and reads back the JSON reply without rounding a single digit. When the last step finishes, `close()` stops the server cleanly.

## Running commands and servers

Every transport spawns child processes directly with `shell: false` so argument words reach the program unchanged. **All JSON requests and replies preserve exact arbitrary-precision integers, and output stays capped at `10 MiB`.**

### `run_cli_step`

Runs one command-line step directly with the validated command words followed by `input.argv`, sending optional UTF-8 `input.stdin`. **A step that spawns cleanly returns `{ exit_code, stdout, stderr }`, while a failed launch, signal kill, or timeout marks the step `not_run` with `transport_error: "spawn-error"`.**

The default timeout is `10` minutes (`600000` ms) unless `timeout_ms` sets a different limit, and captured output stops at `10 MiB`.

For example: Maya runs a step with `timeout_ms: 5000` against a CLI that hangs for 6 seconds. The runner terminates the child and returns `not_run` with `transport_error: "spawn-error"`.

### `create_http_session`

Opens an HTTP test session for either a managed server command or an already running URL, then executes steps against it and stops any managed server when done. **Calling `close()` always tears down a managed server, even when earlier steps fail.**

- When `binding.command` is given, the session reserves a free loopback port on `127.0.0.1`, replaces `{port}` and `{PORT}` in the command words, passes `PORT` and `HOST=127.0.0.1`, spawns with `shell: false`, and waits for `binding.ready` to return HTTP `200` to `399` (or for a TCP connection when `binding.ready` is omitted). On `close()`, it sends `SIGTERM` and escalates to `SIGKILL` if the process does not exit.
- When `binding.url` is given instead, the session sends requests straight to `binding.url` without starting or stopping any server.
- Each step maps `input` fields (`method`, `path`, `params`, `query`, `headers`, `body`) plus optional `HTTP VERB /path/:param` title hints into an HTTP request with exact-integer JSON encoding. Replies read up to `10 MiB`, lowercase all response header names, parse JSON with exact integers intact, and return `{ status, headers, body }`.

It reports a transport failure when:

- the managed server fails to start or reach readiness, or a request fails or exceeds `10 MiB` → `not_run` with `transport_error: "transport-http-error"`

For example: Maya's binding runs `["./shop-server", "--port", "{port}"]` with `ready: "/health"`. The session picks port `41923`, waits for `200` on `http://127.0.0.1:41923/health`, runs three steps, and kills the server in `close()` after step 2 fails.

### `create_mcp_session`

Starts one stdio MCP server with `shell: false`, exchanges newline-delimited JSON-RPC 2.0 messages, and closes stdin and the child process in `close()`. **The session sends `initialize` and `notifications/initialized` once at startup, then calls tools with exact-integer JSON preservation.**

Each step invokes `tools/call` and picks the tool name from the first source that is present:

1. `input.tool` or `input.name`, passing `input.arguments`
2. `binding.tool`
3. `step.operation`

A normal call returns `{ result }`. When `result.isError` is `true` on a step that expects an error, the session surfaces the structured error in `{ error }`.

It reports a transport failure when:

- the server fails to spawn, fails the handshake, or drops stdio mid-call → `transport-mcp-error`

For example: Maya runs a step whose `input` has no `tool` or `name`, `binding.tool` is omitted, and `step.operation` is `place_order`. The session calls `tools/call` for `place_order` and terminates the server in `close()`.

## Separating harness trouble from program results

### `is_transport_or_harness_error`

Checks a step result and answers `{ is_infra_error: bool }` so comparators can tell harness failures apart from real program answers. **Any `not_run`, `transport_error`, or harness error code counts as infrastructure trouble, never as program behavior.**

It returns `{ is_infra_error: true }` when the result carries `not_run`, `transport_error`, or an error code matching:

- `door-*`
- `transport-*`
- `unbound-port`
- `unknown-sim-port`
- `fixture-lookup-miss`
- `missing-fixture-case`
- `spawn-error`

For example: a step returns `error: "transport-http-error"` because port `41923` refused connections. `is_transport_or_harness_error` returns `{ is_infra_error: true }` so parity checks do not compare it against a real domain error.
