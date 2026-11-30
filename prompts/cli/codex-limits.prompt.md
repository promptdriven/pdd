# Read Codex account limits

Probes a Codex CLI account's rate-limit status and usage windows over a bounded local App Server exchange without making model calls or touching paid reset credits. Normalizes primary and weekly quota windows so health checks, login pools, and Cloud usage reporters stop safely before exhausting quotas or burning paid credits.

## Dependencies

None (no peer prompts). Node `child_process` supplies a bounded subprocess transport. Protocol authority: [official App Server reference](https://developers.openai.com/codex/app-server) (only initialization and rate-limit read are used; no model call).

## Domain decisions

### Bounded App Server exchange and shutdown

```mermaid
flowchart TD
    A["Spawn Codex app-server"] --> B["Send initialize request"]
    B --> C{"Valid object reply?"}
    C -->|No| F["Classify as unknown"]
    C -->|Yes| D["Send initialized and read rate limits"]
    D --> E{"Valid limits reply within bounds?"}
    E -->|No| F
    E -->|Yes| G["Normalize windows and return result"]
    F --> H["Graceful stop then forced cleanup"]
    G --> H
```

- Start only `command` with arguments `app-server --listen stdio://` and the exact caller `env` and `cwd`.
- Send newline-delimited JSON: `initialize` (id `1`) with `clientInfo` (`name`: `"pdd_health"`, `title`: `"PDD health"`, `version`: `1`).
- After a successful `initialize` reply, send `initialized` and `account/rateLimits/read` (id `2`).
- Send no other method, including model, thread, turn, auth, logout, credit, purchase, or reset methods.
- Discard `stderr`, and bound the exchange to 10 seconds (`timeoutMs` default `10000`) and 1 MiB of output.
- Each parsed protocol frame must be a non-null, non-array object; JSON `null`, an array, or a scalar is a protocol error that returns `unknown` and stops the child without throwing from the stream callback.
- Already closed children and failed spawns need no stop. Otherwise end child `stdin`, send `SIGTERM`, and wait up to 1 second total for close before returning the selected result.
- If the direct child has not exited after 500 ms, send `SIGKILL`. After another 500 ms without close, destroy `stdin`, `stdout`, and `stderr`, unref the child, and return so descendants holding inherited pipes cannot hang completion.
- Never log or return raw messages, errors, credentials, account identity, credit balances, or reset-credit metadata.

### Window validation and blocking rules

Select the `codex` bucket in `rateLimitsByLimitId` when present, else `rateLimits`, ignoring all unrelated fields. A window is valid only with finite `usedPercent` at least `0`, and `resetsAt` either `null` or a finite non-negative Unix seconds value within `Date` range.

| Condition | Result state | Threshold / metric rule |
|---|---|---|
| Short primary window (such as 300 minutes) | `limited` | Blocks at `100%` or above |
| Secondary window, or primary with `windowDurationMins` at least `1440` (e.g. 7-day 10,080-minute OpenAI Pro window with `secondary` null) | `limited` | Blocks at `weeklyStopPercent` or above (finite in `(0, 100]`) |
| Single-window Pro or credit-enabled account (`secondary` absent or `null`, no shorter `windowDurationMins`, and `planType` is `"pro"` or `credits.hasCredits` is `true`) | `limited` | Blocks at `weeklyStopPercent` or above so Pro and credit-enabled accounts stop before paid extra credits burn |
| Nonblank `rateLimitReachedType` or `spendControlReached` is `true` (on bucket or reply) | `limited` | Blocks immediately; preserve a block even when reset time is `null` |
| Missing windows with no explicit reached type, malformed bucket/window, protocol error, missing binary, timeout, or early exit | `unknown` | All metric fields return `null` |
| Valid windows below all thresholds | `healthy` | Maximum `usedPercent` returned |

- For reached windows, return the latest reset timestamp across reached windows (all must clear); if any reached window has an unknown reset, return `null`.
- A past reset timestamp alone never proves recovery; callers must read the account again.
- `parseCodexUsageWindows` and `readCodexUsageWindows` preserve `parseCodexLimits` / `readCodexLimits` behavior unchanged and add normalized 5-hour and 7-day fields (ISO-8601 UTC strings or `null` for `*_reset_at`) for Cloud usage reports without touching reset credits.

## Operations

Owned module: `src/codex-limits.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `readCodexLimits` | `{command, cwd, env, weeklyStopPercent=97}`, `ports={spawn?}` (async) | `{state, resetAt, usedPercent}` | None | None |
| `parseCodexLimits` | `reply`, `{weeklyStopPercent=97}={}` | `{state, resetAt, usedPercent}` | None | None |
| `readCodexUsageWindows` | `{command, cwd, env, weeklyStopPercent=100, timeoutMs=10000}`, `ports={spawn?}` (async) | `{state, resetAt, usedPercent, five_hour_used_percent, five_hour_reset_at, weekly_used_percent, weekly_reset_at, limit_reached}` | None | None |
| `parseCodexUsageWindows` | `reply`, `{weeklyStopPercent=100}={}` | `{state, resetAt, usedPercent, five_hour_used_percent, five_hour_reset_at, weekly_used_percent, weekly_reset_at, limit_reached}` | None | None |

### Output field types

| Field | Type | Notes |
|---|---|---|
| `state` | `"healthy"`, `"limited"`, or `"unknown"` | Always present |
| `resetAt` | epoch ms number or `null` | `null` when unknown or no block reset |
| `usedPercent` | number or `null` | Maximum valid window `usedPercent`, or `null` when `unknown` |
| `five_hour_used_percent`, `weekly_used_percent` | number or `null` | Usage window percentages (`*UsageWindows` only) |
| `five_hour_reset_at`, `weekly_reset_at` | ISO-8601 UTC string or `null` | Usage window reset times (`*UsageWindows` only) |
| `limit_reached` | boolean | Whether any limit condition triggered (`*UsageWindows` only) |
