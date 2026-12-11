# Read the Prompt Interpreter build

As a developer using PDD in the terminal, I want a detailed version command, so that I can report which local CLI and Prompt Interpreter build I use.

## Acceptance criteria

1. `pdd -V` behaves like `pdd --version`: stdout contains only the installed package version and a newline, existing local diagnostics stay unchanged, and no interpreter or token read occurs.
2. `pdd -VV` prints the installed package version, the Prompt Interpreter's reported build identifier (shortened to 8 hex characters by default, or full 40 hex characters with `--verbose`/`--json`), and its exact supported interface and test format IDs, then exits with code 0.
3. When existing GitHub sign-in, Prompt Interpreter access, or usable build metadata is unavailable, `pdd -VV` prints the local version and "PDD interpreter: unknown", then exits with code 0 without asking for sign-in.
4. `pdd -VV` uses at most one metadata GET with a ten-second limit, sends no source, starts no model or prompt job, and prints no credential, raw server message, or control character.
5. Invalid version syntax exits with code 2 before token reads, network access, or other command effects.

## What must not change

- Ordinary `--version` and `-V` keep version-only stdout and local stderr diagnostics; `-VV` skips local PATH and stale-skill diagnostics.
- Other commands, help behavior, origin validation, and account selection keep their current behavior.

## Rules to check

- Use only existing noninteractive GitHub credentials; a missing token or invalid origin prevents the metadata GET.
- A redirect, HTTP failure, malformed response, or unsafe build never becomes a known build; missing or unsafe format lists print "unknown" and an empty list prints "none".
- No retries, uploads, state writes, job creation, or AI calls are permitted; native tests verify process/fetch wiring, timeouts, aborts, and redirects.

```pdd-boundary
prompts/cli/pdd-cli.prompt.md
prompts/cli/interpreter-version.prompt.md
```
