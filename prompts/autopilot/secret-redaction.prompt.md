# Autopilot outbound secret redaction

Own `src/autopilot/secret-redaction.mjs`. It provides the mandatory
fail-closed outbound redaction choke point for Autopilot GitHub comments,
pull request bodies, workpads, alerts, and JSONL ledger records.

## Domain decisions

- **In-memory secret registration (`registerEnvSecrets`).** Collects non-empty
  string values from env keys matching secret, credential, token, password,
  passwd, authorization, cookie, API key, `_key`, webhook, private/signing/access
  key, or DSN patterns plus `extraSecrets`. Skips non-strings, values with
  trimmed length `< 4` (blocking whitespace poisoning), trivial flags (`0`, `1`,
  `true`, `false`, `yes`, `no`), and pure-digit values under token-count keys
  matching `(?:^|[_-])(?:tokens|token[_-]?count)$` (such as
  `CLAUDE_CODE_MAX_OUTPUT_TOKENS`) while keeping non-digit strings under those
  keys. Calls `rememberSecrets` in memory only and returns the registered count.
- **Ordered text sanitization (`redactOutbound`).** Converts `null`/`undefined`
  to `''` and other values via `String`. Before invoking the redactor (default
  shared `redactSecrets`) and Autopilot patterns, strips full ECMA-48 ANSI CSI
  (including colon parameter bytes for truecolor) and single-line OSC
  sequences, normalizes `\r\n` to `\n`, and strips unsafe control bytes (`\r`,
  `\x00`, `\x07`, `\x08`, bare `\x1b`, C0/C1/DEL except `\t`/`\n`) and Unicode
  bidi overrides (`\u202a`–`\u202e`, `\u2066`–`\u2069`) so injected bytes can
  never reassemble a raw credential. Harvests `process.env` plus `extraSecrets`
  through the same safe filter (`ENV_SECRET_KEY_RE`, trimmed length `>= 4`,
  non-trivial, skipping pure-digit token-count keys) before calling the
  redactor so blank or numeric token-count env values are never injected.
  After core redaction, scrubs Slack (`hooks.slack[-gov].com` with optional
  `:port`) and Discord (`[canary.|ptb.]discord[app].com` with optional `:port`
  and `/api/vN/`) webhooks, generic credential URLs (`scheme://user:pass@host`),
  URL `#fragment` secret params, underscore-prefixed or leading-underscore
  secret assignments (`*_token=`, `*_secret=`, `*_password=`, `*_passwd=`,
  `*_credential=`, `*_cookie=`, `*_auth=`, and `api`/`private`/`signing`/
  `access`/`secret`/`encryption`/`master`/`auth`/`session`/`webhook`
  `[_-]key=`, including unclosed quoted values ending with `\`), and
  non-alphanumeric-preceded GitHub (`gh[pousr]_`, `github_pat_`), Slack
  (`xox[baprs]-`), and AWS (`AKIA`, `ASIA`) tokens, plus a final control strip.
- **Structure-preserving JSONL redaction (`redactJsonLine`).** Unwraps boxed
  primitives (`String`, `Number`, `Boolean`, `BigInt`, `Symbol`, including
  cross-realm via `node:util` `types`) before plain-object traversal so
  `new String` never dumps characters via `Object.keys`. Walks objects, arrays,
  `Date`, `URL`, `Buffer`, `ArrayBufferView`, `ArrayBuffer`, and `Error` with a
  `WeakSet` cycle guard and depth cap of 32. Decodes binary buffers/views as
  UTF-8 and passes them (and `URL.href`) through strict redaction instead of
  emitting byte maps. Redacts every string value and object key. Under
  secret-named keys, preserves finite numbers only for token-count keys
  (`input_tokens`, `output_tokens`, `total_tokens`, `cached_input_tokens`,
  `token_count`), masks other primitives and binary/URL values to `[redacted]`,
  and masks opaque primitive array items while recursing into nested objects
  and arrays. Converts non-finite numbers to `null`, escapes `\u2028`/`\u2029`,
  and emits single-line JSON.
- **Fail-closed error handling.** Any thrown error (throwing `toString()`,
  throwing/non-string redactor seam, cycle, depth `> 32`, `BigInt`, throwing
  getter) suppresses all raw input and error text: `redactOutbound` returns
  `FAIL_CLOSED_REDACTED` and `redactJsonLine` returns valid single-line JSON
  with `redacted: true` and `error: FAIL_CLOSED_REDACTED`.

| Stage | Input handled | Fail-closed outcome |
|---|---|---|
| `registerEnvSecrets` | Env map + explicit `extraSecrets` | In-memory only; whitespace, trivial flags, and numeric `*_tokens` skipped |
| `redactOutbound` | Comments, PR bodies, alerts, logs | Pre/post control+bidi strip; returns `FAIL_CLOSED_REDACTED` on error |
| `redactJsonLine` | Objects, arrays, `Buffer`/`URL`/`Error` | Returns `{"redacted":true,"error":"[redaction-failed: output suppressed]"}` |

## Public contract

- `FAIL_CLOSED_REDACTED` — `'[redaction-failed: output suppressed]'`.
- `registerEnvSecrets(env = process.env, extraSecrets = []) -> number`
- `redactOutbound(text, extraSecrets = [], options = {}) -> string`
- `redactJsonLine(obj, extraSecrets = [], options = {}) -> string`

## Dependencies

- Node built-in: `node:util` (`types`).
- [Shared secret redaction](../cli/secret-redaction.prompt.md)

## Native outbound boundaries

The Rust runner applies the outbound scrubber before sending prompt text to the provider and before emitting diagnostics, logs and GitHub metadata. Cover adjacent tokens, structured credentials, API key assignments, PEM private keys, Codex gateway grants and values registered from the operator environment. Preserve ordinary text.

Native redaction also recognizes Codex gateway grant assignments in text and fields in JSON. Register the real leased value to suppress echoes under unrelated keys.
