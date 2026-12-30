# Shared secret redaction

Keeps an in-memory inventory of known credentials, scrubs exact matches and common token formats out of diagnostic text and chunked streams, and removes unsafe control bytes before output leaves `pdd`.

Command errors, subprocess logs, and HTTP traces often echo headers, URLs, or environment secrets. Without one shared redactor across scalar text and streamed chunks, a token split across a packet boundary or embedded in a URL could leak into terminal output or logs.

**In short**
- Starts when `pdd` loads credentials into memory, formats a diagnostic string, or streams child process output.
- Limits: `0` secrets saved to disk or passed in child `argv`, overlap window sized to the longest known secret, 3-segment JWT tokens, and only `3` control bytes kept (tab, CR, LF).
- When it fails: raw secrets are never written to disk or printed; matched values become `[redacted]` and undecided chunk prefixes wait until the next chunk or `end`.

![Inputs, outputs and dependencies of cli/secret-redaction](../../.pdd/cards/cli/secret-redaction.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `rememberSecrets` | `{ values: text[] }` | `{ remembered: int }` | — | — |
| `knownSecretValues` | `{ env?, secrets?: text[] }` | `{ values: text[] }` | — | — |
| `redactSecrets` | `{ value: text, secrets?: text[] }` | `{ text: text }` | — | — |
| `createStreamRedactor` | `{ secrets?: text[] }` | `{ write, end }` | — | — |

## Dependencies

- [CliConfig](../../contracts/cli.md#cliconfig)

</details>

## One redaction pass from start to finish

Noor launches `pdd test` with `GH_TOKEN=ghp_alpha123456789` in her shell. At startup the redactor gathers `GH_TOKEN` into memory alongside any secrets read from her agent config. Midway through the run, a child process prints `Authorization: Bearer ghp_alpha123456789` split across two 20-byte chunks. The stream redactor holds back the partial prefix until the second chunk arrives, replaces the token with `[redacted]`, and emits clean text with zero raw bytes exposed. **Known secrets live only in memory and are never saved to disk or passed on a child command line.**

## Managing the secret inventory

### `rememberSecrets`

Adds non-empty secret values to the in-memory inventory and returns `{ remembered }` with the count now held.

**Blank entries are skipped, and registering the same secret twice changes nothing.**

Secrets registered here come from credentials read by `pdd`, including agent config overrides, and apply to every later redaction call in the process.

For example: passing `["tok-a", "", "tok-a", "tok-b"]` stores `"tok-a"` and `"tok-b"` once each and ignores the empty string.

### `knownSecretValues`

Returns the combined list of non-empty secret values from the in-memory inventory, matching `env` variables, and any explicit `secrets` passed by the caller.

**Any environment variable whose name signals a credential is gathered automatically without hardcoding every provider.**

An environment variable is included when its value is non-empty and its name contains `TOKEN`, `SECRET`, `PASSWORD`, `PASSWD`, `CREDENTIAL`, `AUTHORIZATION`, or `COOKIE`, ends in `_KEY`, or holds an API key (such as `GH_TOKEN`, `GITHUB_TOKEN`, or `OPENAI_API_KEY`).

For example: `MY_API_KEY=secret-9` and `GITHUB_TOKEN=ghp_123` are returned, while `HOME=/home/noor` and `EMPTY_TOKEN=` are ignored.

## Scrubbing strings and streams

### `redactSecrets`

Scrubs one diagnostic string against all known secrets, credential patterns, and unsafe control bytes, returning `{ text }`.

**All sensitive spans are identified against the original untouched input before substitution, merged, and replaced in one idempotent pass so short known secrets never disrupt URL, Bearer, or Authorization recognition and `[redacted]` is never rescanned.**

First, scan the original input for all sensitive byte spans without mutating it:

- Known secrets: at every character position, match the longest known secret (skipping existing `[redacted]` spans unless a strictly longer secret matches at that position) so unmatched tails stay intact regardless of registration order and repeated calls stay idempotent.
- URL secrets (case-insensitive `http://` and `https://`, covering both valid and malformed URLs): URL userinfo (`https://user:pass@host`) and raw or percent-decoded secret query parameters.
- PEM private keys, including unterminated blocks.
- GitHub (`gh[pousr]_`, `github_pat_`), Anthropic/Claude (`sk-ant-oat`, `sk-ant-`, including short tokens and tokens directly after ANSI escape sequences), OpenAI (`sk-`), Google (`AIza`, `ya29.`), PDD Cloud (`pddg_`), OAuth refresh (`rt_`), and 3-segment `eyJ` JWT tokens.
- `Authorization` header values, and quoted or unquoted `key`, `token`, `password`, `secret`, `api_key`, `authorization`, `cookie`, and `credential` assignments.
- Standalone `Bearer` or `Basic` credentials (even across line breaks), while keeping plain-English auth prose words readable (`token`, `tokens`, `auth`, `authentication`, `authorization`, `header`, `credential`, `scheme`, `prefix`, `format`, `mode`, `access`, `flow`) and skipping arguments that already contain `[redacted]` so messages like `Invalid or expired bearer token.` stay clear and repeated redaction with short secrets stays idempotent.

Second, sort and merge overlapping spans and emit each merged sensitive span once as `[redacted]` (or `=[redacted]` for header/key-value assignments, or stripped userinfo on valid URLs). Finally, remove unsafe control bytes while keeping tab, CR, and LF.

For example: with known secrets `["abc", "abcdef"]`, input `"abcdef_tail"` becomes `"[redacted]_tail"`, not `"[redacted]def_tail"`; with short secret `["er"]`, `"Bearer opaque_cred and er"` becomes `"[redacted] and [redacted]"`; with short secret `["to"]`, `"Bearer token"` becomes `"Bearer [redacted]ken"` on both the first and second redaction pass; and `"Invalid or expired bearer token."` passes through unchanged.

### `createStreamRedactor`

Creates a stateful chunked stream redactor with `write` and `end` methods using the same exact-match, pattern, and control-byte rules across chunk cuts and line breaks.

**The stream redactor never emits an undecided prefix of a known secret across a chunk boundary.**

It keeps a bounded overlap window sized to the longest known secret so even a multi-line secret split across packets matches verbatim. Each `write` returns `(safe_text, raw_consumed)` so callers can enforce byte budgets without storing or forwarding raw secrets. Calling `end` flushes any remaining matches and safe trailing text.

For example: with a 12-byte secret `pddg_9876543` split into `"ok pddg_"` and `"9876543 done"`, the first `write` emits only `"ok "` and holds `"pddg_"`, and the second `write` plus `end` emit `"[redacted] done"`.

## Starting an untrusted repository command

**Untrusted repository commands started by `pdd prove` receive an environment that drops the credential variables, agent session settings, and shell startup hooks listed below regardless of case.** The original environment and the values of accepted variables stay intact. The Client JIT host owns the separate environment rules for local compiler children.

Remove names starting with `GH_`, `GITHUB_`, `CLAUDE_CODE_`, `ANTHROPIC_`, `OPENAI_`, `CODEX_`, `GEMINI_`, `GOOGLE_`, `ANTIGRAVITY_`, `HERDR_`, `PDD_`, or `AWS_`, and names ending in `_TOKEN`, `_SECRET`, `_API_KEY`, or `_PASSWORD`. Also remove `CLAUDECODE`, `CLAUDE_CONFIG_DIR`, `CLAUDE_PID`, `SSH_AUTH_SOCK`, `SSH_AGENT_PID`, `GPG_AGENT_INFO`, `NPM_TOKEN`, `NODE_TEST_CONTEXT`, `BASH_ENV`, and `ENV`.

For example, a repository test command gets the original values of `PATH`, `HOME`, and `LANG` while the parent keeps its `GH_TOKEN`.
