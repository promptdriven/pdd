# Run prompts directly and resolve the pdd.json entrypoint

As a developer launching a PDD app from the terminal, I want to run `pdd <PROMPT.md|STORY|.>` or bare `pdd` using root `pdd.json` `"entry"` without a redundant `pdd run` verb, so that opening an app works on the first command and retired `pdd run` fails clearly.

## Acceptance criteria

1. **drop-run-verb** Running `pdd run prompts/inbox.prompt.md`, `pdd run --help`, or `pdd help run` prints nothing to stdout, prints one guidance line naming `pdd run was removed` and `pdd <PROMPT.md|STORY|.>` to stderr, exits with code 2, and never starts a Prompt Interpreter session.
2. **bare-pdd-uses-entry** In a repository whose `pdd.json` declares `"entry": "prompts/inbox.prompt.md"`, bare `pdd` and `pdd . --page` dispatch `prompts/inbox.prompt.md` to the Prompt Interpreter, while `pdd --help` still prints root help offline with exit code 0 and zero dispatch calls.
3. **bare-pdd-without-entry-prints-help** When `pdd.json` omits `"entry"`, bare `pdd` prints root help advertising `pdd <PROMPT.md|STORY|.>` (without `pdd run`), prints nothing to stderr, exits with code 0, and makes zero dispatch calls.
4. **explicit-target-overrides-entry** Running `pdd prompts/settings.prompt.md` in a repository whose `pdd.json` declares `"entry": "prompts/inbox.prompt.md"` dispatches `prompts/settings.prompt.md` directly.
5. **validate-pdd-json-entry** `resolveProjectEntry` accepts `{"entry": "./prompts/inbox.prompt.md"}` as `"prompts/inbox.prompt.md"` when the file exists, returns `present: false, valid: true` when `"entry"` is omitted, and fails closed (`valid: false`) on path traversal (`../secrets.prompt.md`), non-prompt targets (`src/app.ts`), missing files, or malformed JSON.
6. **invalid-entry-blocks-bare-run** When `pdd.json` carries an invalid `"entry"`, bare `pdd` prints nothing to stdout, prints an error naming `pdd.json` and `"entry"` to stderr, exits with code 2, and makes zero dispatch calls.

## Rules to check

- Retired `pdd run` and invalid `pdd.json` `"entry"` values fail closed before touching credentials or starting a Prompt Interpreter session. Forbidden: executing `dispatch.startRun` on `pdd run`, on `pdd --help`, or on an invalid `"entry"`.
- Explicit `pdd --help` always prints help offline even when `pdd.json` declares or misconfigures `"entry"`. Forbidden: blocking `--help` on config errors.
