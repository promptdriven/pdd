# Shared secret redaction

Own `src/secret-redaction.mjs`. Export `redactSecrets(value, secrets = [])`,
returning a diagnostic string. The validation threat model covers what the child
can print: every nonempty secret-named value in its own environment and every
credential pdd passes to it in arguments, handed-over files or agent-definition
environment overrides. Register those overrides when loading agent definitions,
before they can reach a child. Credentials held only in other processes, such as
an alert bot token that the validation child cannot read, are outside this
completeness guarantee. Collect values from environment
names containing TOKEN, SECRET, PASSWORD, PASSWD, CREDENTIAL, AUTHORIZATION or
COOKIE, names ending in _KEY, and API key names (including GH_TOKEN,
GITHUB_TOKEN and OPENAI_API_KEY). Include explicit caller secrets and gh and
agent credentials read by pdd. Remember these credentials only in memory;
never save the value inventory or include it in child command arguments.
Export `rememberSecrets(...values)` to register read credentials and
`knownSecretValues(env = process.env, secrets = [])` to obtain the deduplicated
inventory, including process environment values and explicit invocation values.
Replace exact values with `[redacted]` before pattern matching or truncation.
For both scalar and stream text, scan original input from left to right. At each
position choose the longest known matching value, consume it in full and resume
after it. Registration order must not expose the tail of a longer match. Do not
rescan replacement text. Preserve unmatched text, including the unmatched tail
of a value that starts inside an already consumed match.

Export `redactingValues(emit, secrets)` with write(text) and end() methods.
It redacts exact values on each independent string stream, using a bounded
overlap window derived from the longest known value. Transport chunks and line
breaks do not end that window. A value containing line breaks is matched as
supplied, without normalization. Scan before discarding oversized lines. Do not
emit an undecided prefix of a known value. At EOF redact complete matches and
release safe remaining text. Call emit(text, original) with strings: text is
safe output and original is the consumed input for internal byte accounting.
Original can contain a secret; never store or forward it. A caller can use
lossless byte strings when it encodes secret values the same way. Preserve
ordinary text and recover after a match.

Pattern redaction is a best-effort extra layer for unknown values, not a
complete guarantee. Reuse the agent guide's string sanitizer: remove URL
user/password and secret query values; redact PEM private keys (including
unterminated blocks), GitHub `gh[pousr]_` and `github_pat_` tokens, OpenAI `sk-`
tokens, PDD Cloud `pddg_` gateway grants, `rt_` OAuth refresh tokens, three-segment
`eyJ` JWTs, Basic/Bearer credentials, and case-insensitive colon/equal pairs for
key, token, password, secret, api_key, authorization, cookie and credential.
Also cover Google `AIza` API keys and `ya29.` access tokens. Pairs accept quoted
or unquoted values. Redact an entire Authorization header value, including
other schemes and any `Authorization: Bearer` or `Authorization: Basic` value.
For standalone `Bearer` or `Basic` phrases outside an `Authorization` header,
preserve plain English auth prose words (`token`, `tokens`, `auth`,
`authentication`, `authorization`, `header`, `headers`, `credential`,
`credentials`, `scheme`, `prefix`, `format`, `mode`, `access`, `flow`,
optionally followed by trailing sentence punctuation) so messages such as
`Invalid or expired bearer token.` or `basic auth` remain readable, while
redacting all non-prose values and actual credentials. Basic/Bearer whitespace
includes line breaks; bounded stream
recognition must retain a pending scheme across whitespace and omitted lines,
then suppress its credential through the next whitespace or EOF. Remove control
bytes except tab, CR and LF. Unknown encodings, unrecognized formats and
arbitrary positional values may evade patterns. Exact matching does not cover
transformed, encoded or altered copies of a known value. Callers must pass
newly learned values before emitting output that can contain them.

## Dependencies

- Native JavaScript strings, regular expressions and URL parsing.
