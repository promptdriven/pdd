# PDD executable entry

Bootstraps the `pdd` CLI with a Node version check before loading any modules. Prevents syntax parse errors on old Node releases while keeping startup thin and free of private launchers or installers.

## Dependencies

- [Public alpha boundary](public-boundary.prompt.md): shared local command scope and contract.
- [Prompting guide](../../skills/pdd/references/prompting.md): authoring standard.

## Domain decisions

### Node version gate

- `npm` only warns about `engines`, so inspect `process.versions.node` before importing anything or running any other check.
- If major version is below `22`, write exact line + newline to `stderr`, write nothing to `stdout`, load nothing else, and exit `1`:
  - `pdd needs Node.js 22 or newer. You have <process.version>. Update Node from https://nodejs.org, then run pdd again.`
- Keep zero static `import` statements, top-level `await`, nullish coalescing, or optional chaining so old Node can parse this file.
- Never check or pin other tools (`codex`, `claude`, `git`, `gh`).

### Command dispatch

- Keep binary name `pdd` (never `pdd-alpha`) with no extra launcher or private adapter.
- After the gate passes, dynamically `import()` local public `runPdd`, pass `process.argv.slice(2)`, and set `process.exitCode` to its returned integer.
- Never install skills here; only `pdd setup` installs skills.

## Operations

Module: `bin/pdd.mjs` (CLI entry; exports no library symbols).

| Entry | Input | Output | Calls | Errors |
|---|---|---|---|---|
| CLI executable | `process.argv.slice(2)`, `process.versions.node` | Sets `process.exitCode` | `runPdd` | Exit `1` |
