# Shared CLI formatting helpers

Own `src/shared/cli-format.mjs` (Layer-0 `shared`). Export `plural(n, singular, pluralForm)`, `pluralWord(n, singular, pluralForm)`, `formatGitRequiredError(commandName)`, and `shortenHomePath(targetPath, home)`.

## Domain decisions

- **Layer-0 purity:** import only Node stdlib (`node:os`, `node:path`) with zero imports from other repository layers.
- **Singular/plural formatting (`plural` and `pluralWord`):**
  - `pluralWord(n, singular, pluralForm = `${singular}s`)` returns `singular` when `Number(n) === 1`, else `pluralForm`. Never emit `(s)` templates.
  - `plural(n, singular, pluralForm = `${singular}s`)` returns `${n} ${pluralWord(n, singular, pluralForm)}`.
- **Unified non-Git repository error (`formatGitRequiredError`):**
  - `formatGitRequiredError(commandName)` returns the 2-line error string:
    ```text
    <commandName> needs a Git repository.
    Fix: run it inside your project, or run `git init`.
    ```
  - Callers print this message to `stderr` and exit `2`.
- **Home path shortening (`shortenHomePath`):**
  - When `targetPath` is empty or non-string, return `''`.
  - When `home` is `undefined`, default to `process.env.HOME || homedir()`; when `home` is explicitly `''` or `null`, return `targetPath` unchanged.
  - Never shorten against `/` or relative paths; shorten exact `$HOME` to `'~'` and paths under `$HOME/` or `$HOME\\` to `'~/...'` (preserving original path outside `$HOME`).

## Dependencies

- Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before changing this prompt.
