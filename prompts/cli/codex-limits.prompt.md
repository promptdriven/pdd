# Read Codex account limits

Reads primary and weekly Codex rate-limit windows over a short read-only `codex app-server` exchange and turns them into clear healthy, limited, or unknown states.

Checking quota must never spend reset credits, wake an AI model, or hang a terminal on a wedged child process. Stopping a weekly or credit-backed seat slightly before `100%` protects users from accidentally burning extra paid credits.

**In short**
- Starts when PDD checks whether a Codex seat still has quota or parses a rate-limit reply from the app server.
- Limits: 10-second default timeout, 1 MiB output cap, 500 ms shutdown escalation steps, and a 97% default weekly stop for limit checks.
- When it fails: it returns `unknown` with empty metrics and stops the child process cleanly.

![Inputs, outputs and dependencies of cli/codex-limits](../../.pdd/cards/cli/codex-limits.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `read_codex_limits` | `{ command, cwd, env, weekly_stop_percent? }` | [UsageLimitWindow](../../contracts/accounts.md#usagelimitwindow) | — | `process.spawn` |
| `parse_codex_limits` | `{ reply, weekly_stop_percent? }` | [UsageLimitWindow](../../contracts/accounts.md#usagelimitwindow) | — | — |
| `read_codex_usage_windows` | `{ command, cwd, env, weekly_stop_percent?, timeout_ms? }` | `{ state, reset_at?, used_percent?, five_hour_used_percent?, five_hour_reset_at?, weekly_used_percent?, weekly_reset_at?, limit_reached: bool }` | — | `process.spawn` |
| `parse_codex_usage_windows` | `{ reply, weekly_stop_percent? }` | `{ state, reset_at?, used_percent?, five_hour_used_percent?, five_hour_reset_at?, weekly_used_percent?, weekly_reset_at?, limit_reached: bool }` | — | — |

## External ports

- `process.spawn`

## Dependencies

- [UsageLimitWindow](../../contracts/accounts.md#usagelimitwindow)

</details>

## One quota check from start to end

At 14:10 Dev checks whether Codex seat `cx4` can take another task. PDD starts `codex app-server --listen stdio://` with the seat's environment and sends `initialize`, `initialized`, and `account/rateLimits/read`. Half a second later the app server replies that the 5-hour window is at `42%` and the 7-day window is at `68%`. PDD closes stdin, sends `SIGTERM`, and reports `healthy` with `used_percent: 68`.

## The read-only app-server exchange

Every live probe spawns only `<command> app-server --listen stdio://` with the caller's exact environment and discards `stderr`. **The exchange calls only `initialize`, `initialized`, and `account/rateLimits/read`, and never touches models, threads, turns, auth, logout, credits, purchases, or resets.**

The newline-delimited JSON messages are:

1. `initialize` with id `1` and `clientInfo: { name: "pdd_health", title: "PDD health", version: "1" }`
2. `initialized` notification
3. `account/rateLimits/read` with id `2`

Each exchange is capped at `10` seconds (unless `timeout_ms` overrides it) and `1 MiB` of output. As soon as a result or error arrives, PDD closes child stdin, sends `SIGTERM`, escalates to `SIGKILL` after `500 ms`, and releases pipes after another `500 ms` so child descendants cannot hang the caller. Raw error text, credentials, identity details, credit balances, and reset-credit fields never leave this module.

For example: a broken `codex` binary stalls after `initialize` and leaves a grandchild holding stdout open. At 10 seconds PDD closes stdin, sends `SIGTERM`, sends `SIGKILL` 500 ms later, releases the pipes 500 ms after that, and returns `state: "unknown"`.

## Reading and normalizing quota windows

### `read_codex_limits`

Runs one bounded read-only app-server exchange and returns the normalized limit state. **Any missing binary, timeout, output overflow, early exit, or malformed reply becomes `state: "unknown"` with `null` metrics.**

### `parse_codex_limits`

Turns one `account/rateLimits/read` JSON payload into `{ state, reset_at, used_percent }`, where `state` is `"healthy"`, `"limited"`, or `"unknown"`, `reset_at` is epoch milliseconds or `null`, and `used_percent` is the highest window percentage. **Short primary windows block at `100%`, while weekly or credit-backed windows block early at `weekly_stop_percent` (default `97%`).**

Read these selection and blocking rules in order:

1. Prefer the `codex` bucket inside `rateLimitsByLimitId`; otherwise use `rateLimits`.
2. Every frame must be a non-null, non-array JSON object with finite `usedPercent` at least `0` and `resetsAt` either `null` or finite non-negative Unix seconds. Malformed data, or missing windows with no explicit reached marker, returns `state: "unknown"` with `null` metrics.
3. Explicit `rateLimitReachedType` or `spendControlReached: true` marks the seat `"limited"`.
4. A short primary window (such as `300` minutes) marks `"limited"` at `100%` or above.
5. Any secondary window, any primary window with `windowDurationMins` of `1440` or more (such as a 7-day `10080`-minute Pro weekly window), or a single-window Pro/credit-enabled seat marks `"limited"` at `weekly_stop_percent` or above (default `97%`).
6. When more than one window is reached, `reset_at` is the latest reset timestamp among them, or `null` if any reached window has no reset time.

For example: a Pro seat reports a 5-hour window at `40%` and a 7-day `10080`-minute window at `97.5%` with `resetsAt: 1767225600`. Because `97.5%` meets the default `97%` weekly stop, `parse_codex_limits` returns `state: "limited"`, `used_percent: 97.5`, and `reset_at: 1767225600000`.

### `read_codex_usage_windows`

Runs the same bounded read-only app-server exchange (honoring an optional `timeout_ms`) and formats structured 5-hour and 7-day telemetry for Cloud reporting. **When the probe fails or times out, it returns `state: "unknown"`, `limit_reached: false`, and `null` window fields.**

### `parse_codex_usage_windows`

Extracts structured 5-hour and 7-day usage percentages, ISO-8601 UTC reset timestamps, and `limit_reached` from one `account/rateLimits/read` reply. **It applies the same bucket and validation rules as `parse_codex_limits`, with `weekly_stop_percent` defaulting to `100%` so Cloud reports exact saturation.**

Reset timestamps are formatted as ISO-8601 UTC strings (or `null` when absent). `limit_reached` is `true` whenever the seat classifies as limited, and `false` otherwise.

For example: Dev's seat reports a 5-hour window at `100%` resetting at `2026-06-01T18:00:00Z` and a 7-day window at `64%` resetting at `2026-06-05T00:00:00Z`. `parse_codex_usage_windows` sets `five_hour_used_percent: 100`, `five_hour_reset_at: "2026-06-01T18:00:00Z"`, `weekly_used_percent: 64`, `weekly_reset_at: "2026-06-05T00:00:00Z"`, and `limit_reached: true`.
