# Name the Prompt Interpreter

As a developer reading PDD CLI help and messages, I want pdd to refer consistently to the hosted service as the "Prompt Interpreter", so that I know which hosted service checks and runs my prompts.

## Acceptance criteria

1. `pdd --help` names the `Prompt Interpreter` for `pdd test` and `pdd run`, prints nothing to stderr, and exits with code 0.
2. `pdd test --help` states that it runs Story tests on the `Prompt Interpreter`, prints nothing to stderr, and exits with code 0.
3. `pdd lint --help --all` states that `pdd lint --remote` runs hosted `Prompt Interpreter` cross-prompt lint with `0 AI calls`, prints nothing to stderr, and exits with code 0.
4. `pdd run --help` and `pdd . --help` state that they run prompts live on the `Prompt Interpreter` using `gh sign-in`, print nothing to stderr, and exit with code 0.

## What must not change

- Commands, options, exit codes, and stdout structure stay consistent across help pages.
- Machine-read identifiers stay stable: `prompt-runtime.*` schema IDs, `PDD_RUNTIME_URL`, `~/.pdd/runtime`, and verbatim server responses.

## Rules to check

- Every user-facing help line, progress line, status line, and Run guide line written by pdd refers to the hosted service as the `Prompt Interpreter`. Forbidden: inconsistent service names in user-facing CLI text or altering machine-read settings such as `PDD_RUNTIME_URL` and `prompt-runtime.*`.
- Native CLI tests verify error, progress, and status wording alongside the help checks covered by this scenario.
