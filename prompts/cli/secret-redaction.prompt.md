# Shared secret redaction

Scrub known secret values and best-effort credential patterns from scalar diagnostics and chunked output streams so child processes never leak environment or passed credentials. Keep the secret inventory strictly in memory without saving it to disk or passing it in child command arguments.

## Dependencies

- Native JavaScript strings, regular expressions, and URL parsing.

## Domain decisions

### Threat model and secret inventory

- **Completeness scope:** covers what a validation child can print: nonempty secret-named env values plus credentials `pdd` passes via arguments, handed-over files, or agent-definition env overrides (register overrides when loading definitions, before reaching a child).
- **Out of scope:** credentials held only in other processes (such as an alert bot token the validation child cannot read) are outside this completeness guarantee.
- **Collected env names:** names containing `TOKEN`, `SECRET`, `PASSWORD`, `PASSWD`, `CREDENTIAL`, `AUTHORIZATION`, or `COOKIE`, names ending in `_KEY`, and API key names (including `GH_TOKEN`, `GITHUB_TOKEN`, `OPENAI_API_KEY`), plus explicit caller secrets and `gh`/agent credentials read by `pdd`.
- **Memory-only inventory:** register read credentials with `rememberSecrets` and obtain the deduplicated inventory (process env + explicit invocation values) via `knownSecretValues`; never persist it or pass it in child command arguments.

### Exact-value matching and streaming

- **Left-to-right longest match:** replace exact values with `[redacted]` before pattern matching or truncation. Scan scalar and stream input left to right, consuming the longest known match at each position so registration order never exposes a longer match's tail.
- **No rescanning:** never rescan replacement text; preserve unmatched text, including the unmatched tail of a value starting inside an already consumed match.
- **Stream overlap (`redactingValues`):** redact exact values per stream (`write(text)`, `end()`) with a bounded overlap window from the longest known value. Chunks and line breaks never end that window; multiline values match as supplied without normalization.
- **Scan, EOF, & emit:** scan before dropping oversized lines; never emit an undecided secret prefix; at EOF redact complete matches and flush remaining text. Call `emit(text, original)` (`text` is safe output; `original` is consumed input for internal byte accounting—may hold secrets, never store/forward).
- **Encoding & recovery:** callers may pass lossless byte strings if secrets use the same encoding; preserve ordinary text and recover after matches.

### Best-effort pattern sanitization

Secondary layer for unknown values (not a complete guarantee), reusing the agent guide's string sanitizer:

| Class | Redaction rule |
|---|---|
| URLs & keys | Strip URL user/password and secret query values; redact PEM private keys (including unterminated blocks) |
| Tokens | GitHub `gh[pousr]_` and `github_pat_`, OpenAI `sk-`, PDD Cloud `pddg_` gateway grants, `rt_` OAuth refresh tokens, 3-segment `eyJ` JWTs, Google `AIza` API keys, `ya29.` access tokens |
| Auth headers | Basic/Bearer credentials and entire `Authorization` header values (including other schemes); Basic/Bearer whitespace includes line breaks, keeping a pending scheme in streams across whitespace/omitted lines until next whitespace or EOF |
| Pairs & control | Case-insensitive colon/equal pairs (quoted/unquoted) for `key`, `token`, `password`, `secret`, `api_key`, `authorization`, `cookie`, `credential`; drop control bytes except tab, CR, LF |

- **Limits:** unknown encodings, unrecognized formats, and positional values may evade patterns; exact matching excludes transformed/encoded/altered copies; callers must pass newly learned values before emitting output containing them.

## Operations

Module: `src/secret-redaction.mjs`.

| Operation | Input | Output |
|---|---|---|
| `redactSecrets` | `value`, `secrets = []` | Diagnostic string |
| `rememberSecrets` | `...values` | Updates in-memory inventory |
| `knownSecretValues` | `env = process.env`, `secrets = []` | Deduplicated `string[]` |
| `redactingValues` | `emit`, `secrets` | `{ write(text), end() }` |
