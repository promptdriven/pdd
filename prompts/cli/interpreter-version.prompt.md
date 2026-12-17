# Detailed interpreter version

Fetches the Prompt Interpreter's `/v1/version` build metadata with one bounded GET request for `pdd -VV`, while always keeping local CLI version reporting available when sign-in, network, or remote metadata is missing.

Developers reporting a bug need to know which CLI and Prompt Interpreter build answered, without `pdd -VV` failing offline, prompting for sign-in, retrying in a loop, or printing raw untrusted server text into a terminal.

**In short**
- Starts when a person runs `pdd -VV`, optionally with `--verbose` or `--json`.
- Limits: at most 1 origin check, 1 token read capped at `2000` ms, and 1 `GET /v1/version` request capped at `10000` ms with redirects disabled; at most `32` format IDs per format list.
- When it fails: unavailable or malformed remote metadata prints the local version with `PDD interpreter: unknown` and still exits `0` with empty `stderr`.

![Inputs, outputs and dependencies of cli/interpreter-version](../../.pdd/cards/cli/interpreter-version.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `runDetailedVersion` | `{ version: text, env?, verbose?: bool, json?: bool }` | `{ exit_code: int, stdout: text, stderr: text }` | — | `origin.resolve`, `credentials.readToken`, `metadata.get` |

## External ports

- `origin.resolve`
- `credentials.readToken`
- `metadata.get`

## Dependencies

- [InterpreterVersionInfo](../../contracts/cli.md#interpreterversioninfo)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## One version probe from start to end

Sam runs `pdd -VV` on CLI version `0.1.29`. The probe resolves the default HTTPS origin, reads her existing `gh` token within 2 seconds, and sends one `GET /v1/version` request with a 10-second timeout and manual redirects. The server returns valid 40-hex `engine_sha` and `service_sha` values plus its supported format lists. Sam sees `PDD CLI: 0.1.29`, `PDD interpreter: 01234567`, `PDD service: fedcba09`, and the format lines, with empty `stderr` and exit `0`.

## Reporting repository setup

When `pdd init` adds generated-card rules, the terminal says `Updated .gitattributes with generated prompt-card rules.`

## Probing and validating remote metadata

### `runDetailedVersion`

Runs the bounded three-step metadata check once and formats plain text or JSON output. **Every outcome — known, offline, unauthenticated, or malformed — returns `exit_code: 0` and `stderr: ""` without printing credentials, raw server text, or control characters.**

Execute these three steps in exact order and stop as `unknown` at the first step that fails:

1. Call `origin.resolve({ env: addressEnv })` once, passing only `PDD_RUNTIME_URL` when present in `env`. If invalid, finish as `unknown` immediately without calling `credentials.readToken` or `metadata.get`.
2. Call `credentials.readToken({ timeoutMs: 2000 })` once (native default runs `gh auth token` with ignored stdin and never prompts or signs in). If the token is empty or unreadable, finish as `unknown` immediately without calling `metadata.get`. Keep tokens strictly in memory and request headers.
3. Call `metadata.get({ origin, path: "/v1/version", method: "GET", token, timeoutMs: 10000, redirect: "manual" })` once. Never follow redirects, retry, upload source, write state, start a job, or invoke an AI model.

Validate every field strictly before printing:

- `engine_sha`: must be exactly `40` hexadecimal digits (any letter case, converted to lowercase). Any transport failure, timeout, non-`200` status, non-JSON or non-object body, or missing or malformed `engine_sha` finishes as `unknown`.
- `service_sha`: optional own property on the payload validated with the same 40-hex rule. If omitted, omit the `PDD service:` line (and omit `service_sha` in JSON). If present and valid, print it in lowercase; if present as `"unknown"` or any value that is not 40 hex digits, print `PDD service: unknown` and drop raw server text.
- `formats.interface`, `formats.test`, and `formats.app_map`: each must be a list of at most `32` strings matching `^prompt-runtime\.[a-z0-9][a-z0-9._-]{0,127}$`. Print a valid non-empty list joined by `, `, an empty valid list as `none`, and a missing or invalid list as `unknown`.
- Ignore every other field (`model`, `api_version`, `message`, arbitrary prose) so untrusted text and control characters never reach `stdout`.

Output formatting:

- Text mode (`json` not `true`): every line ends with `\n`, starting with `PDD CLI: <version>`.
  - Unknown build prints only `PDD CLI: <version>` followed by `PDD interpreter: unknown`.
  - Known build prints `PDD CLI: <version>`, `PDD interpreter: <sha>` (first `8` lowercase hex characters by default, or all `40` when `verbose` is `true`), optional `PDD service: <service_sha>` when `service_sha` is an own property (first `8` lowercase hex characters by default, all `40` when `verbose` is `true`, or `unknown` when invalid), then `Interface formats: <value>`, `Test formats: <value>`, and the `app_map` format line (labeled with `App`, a hyphen, and `map formats: <value>`).
- JSON mode (`json: true`): pretty-printed JSON containing `cli_version`, `interpreter_sha` (full 40-char lowercase hex or `null`), optional `service_sha` (when present on metadata), and `formats` (`interface`, `test`, `app_map` arrays or `null`) when known.

For example: `/v1/version` returns `engine_sha: "0123456789abcdef0123456789abcdef01234567"`, `service_sha: "bad\u001b[2Jprose"`, `formats.interface: ["prompt-runtime.interface.v4"]`, and `formats.test: []`. `runDetailedVersion` prints `PDD CLI: 0.1.29`, `PDD interpreter: 01234567`, `PDD service: unknown`, `Interface formats: prompt-runtime.interface.v4`, and `Test formats: none`, with zero control characters and exit `0`.
