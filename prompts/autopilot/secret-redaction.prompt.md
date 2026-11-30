# Autopilot outbound secret redaction

Provides the mandatory fail-closed outbound redaction choke point for Autopilot GitHub comments, pull request bodies, workpads, alerts, and JSONL ledger records. Guarantees that control-byte tricks, boxed primitives, binary buffers, or serialization errors never leak raw secrets outside the local machine.

## Dependencies

- Node built-in: `node:util` (`types`).
- [Shared secret redaction](../cli/secret-redaction.prompt.md) — supplies `redactSecrets` and `rememberSecrets`.

## Domain decisions

The rules below apply to inputs passed to `registerEnvSecrets`, `redactOutbound`, and `redactJsonLine`. Every failure suppresses raw input and exception text rather than letting unredacted data escape.

```mermaid
flowchart TD
    In["Outbound text or structured value"] --> Mode{"Structured JSONL or plain text"}
    Mode -->|"JSONL"| Walk["Unwrap boxed primitives and walk with cycle and depth guards"]
    Walk --> Decode["Decode buffers and URLs, mask secret keys, redact strings"]
    Decode --> Emit["Escape line separators and emit single-line JSON"]
    Mode -->|"Text"| Pre["Strip ANSI, controls, and bidi overrides"]
    Pre --> Core["Harvest safe env secrets and run core redactor"]
    Core --> Extra["Scrub webhooks, URLs, assignments, tokens, and final controls"]
    Walk -.->|"Any error or cap"| FailJson["Return fail-closed redacted JSON line"]
    Pre -.->|"Any error"| FailText["Return fail-closed sentinel text"]
```

### In-memory secret registration (`registerEnvSecrets`)

- Collect non-empty string values from `extraSecrets` and environment keys matching secret, credential, token, password, passwd, authorization, cookie, API key, `_key`, webhook, private/signing/access key, or DSN patterns.
- Skip non-strings, values with trimmed length under `4` (preventing whitespace poisoning), and trivial flag values (`0`, `1`, `true`, `false`, `yes`, `no`).
- Skip pure-digit values under token-count keys ending in `tokens`, `token_count`, or `token-count` (such as `CLAUDE_CODE_MAX_OUTPUT_TOKENS`) while still registering non-digit strings under those keys.
- Register collected values in memory via `rememberSecrets` only (never writing disk) and return the registered count.

### Ordered text sanitization (`redactOutbound`)

- Convert omitted or `null` input to `""` and all other values to text.
- **Pre-redaction strip:** Remove full ECMA-48 ANSI CSI sequences (including colon parameters for truecolor) and single-line OSC sequences, normalize CRLF to LF, and strip unsafe control bytes (CR, NUL, BEL, BS, bare ESC, C0/C1/DEL except tab and LF) plus Unicode bidi overrides (`U+202A`–`U+202E`, `U+2066`–`U+2069`).
- Harvest `process.env` plus `extraSecrets` through the same safe filter as `registerEnvSecrets` before invoking the redactor (default `redactSecrets`) so blank or numeric token-count env values are never injected.
- **Post-redaction scrub:** After core redaction, scrub all patterns below, then run a final control-byte strip:
  - Slack (`hooks.slack.com` / `hooks.slack-gov.com` with optional port) and Discord (`discord.com` / `discordapp.com` with optional `canary.`/`ptb.`, port, and `/api/vN/`) webhooks.
  - Generic credential URLs (`scheme://user:pass@host`) and URL `#fragment` secret parameters.
  - Underscore-prefixed or leading-underscore secret assignments (`*_token=`, `*_secret=`, `*_password=`, `*_passwd=`, `*_credential=`, `*_cookie=`, `*_auth=`, and `api`/`private`/`signing`/`access`/`secret`/`encryption`/`master`/`auth`/`session`/`webhook` `_key=` or `-key=`, including unclosed quoted values ending with `\`).
  - Non-alphanumeric-preceded GitHub (`ghp_`, `gho_`, `ghu_`, `ghs_`, `ghr_`, `github_pat_`), Slack (`xoxb-`, `xoxa-`, `xoxp-`, `xoxr-`, `xoxs-`), and AWS (`AKIA`, `ASIA`) tokens.

### Structure-preserving JSONL redaction (`redactJsonLine`)

- Unwrap boxed primitives (`String`, `Number`, `Boolean`, `BigInt`, `Symbol`, including cross-realm instances via `node:util` `types`) before plain-object traversal so boxed strings never expand into character maps.
- Traverse plain objects, arrays, `Date`, `URL`, `Buffer`, `ArrayBufferView`, `ArrayBuffer`, and `Error` with a cycle guard and maximum depth of `32`.
- Decode binary buffers and views as UTF-8 and pass them (plus `URL.href`) through strict text redaction instead of emitting raw byte maps; redact every string value and object key.
- Under secret-named keys, preserve finite numbers only for token-count keys (`input_tokens`, `output_tokens`, `total_tokens`, `cached_input_tokens`, `token_count`), mask other primitives and binary/URL values to `"[redacted]"`, and mask opaque primitive array items while recursing into nested objects and arrays.
- Convert non-finite numbers to `null`, escape `U+2028` and `U+2029`, and emit single-line JSON.

### Fail-closed error handling

Any error (throwing string conversion, throwing or non-string redactor seam, circular reference, depth past `32`, `BigInt`, or throwing getter) suppresses all raw input and exception text:

| Operation | Fail-closed return value |
|---|---|
| `redactOutbound` | `FAIL_CLOSED_REDACTED` (`"[redaction-failed: output suppressed]"`) |
| `redactJsonLine` | `{"redacted":true,"error":"[redaction-failed: output suppressed]"}` |

## Operations

Export `FAIL_CLOSED_REDACTED`, `registerEnvSecrets`, `redactOutbound`, and `redactJsonLine` from `src/autopilot/secret-redaction.mjs`.

| Operation | Input | Output | Calls |
|---|---|---|---|
| `FAIL_CLOSED_REDACTED` | Constant | `"[redaction-failed: output suppressed]"` | None |
| `registerEnvSecrets` | `env` (default `process.env`), `extraSecrets` (default empty list) | Registered secret count (integer) | `rememberSecrets` |
| `redactOutbound` | `text`, `extraSecrets` (default empty list), `options` (default empty record) | Redacted text | `redactSecrets` |
| `redactJsonLine` | `obj`, `extraSecrets` (default empty list), `options` (default empty record) | Single-line redacted JSON text | `redactSecrets` |
