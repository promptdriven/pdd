# PDD state-to-exit table

Maps Runtime check and lint outcome states to fixed PDD process exit codes, plus the command and test-selection error exit code. Pure module with no I/O, clock, network, or mutable state.

## Dependencies

None.

## Domain decisions

Runtime decides each row state and group `overall`; PDD maps `overall` to the process exit code with this fixed table:

| Outcome or public state | Verdict | Exit code |
|---|---|---|
| `passed` | PASS | `0` |
| `failed` | FAIL | `1` |
| `unknown`, `waiting`, `sent`, `partial`, `queued`, `running` | NO VERDICT | `3` |
| `refused` | REFUSED | `4` |
| `not_run`, `not run` | NOT RUN | `5` |
| PDD command or test-selection error | none | `2` (`COMMAND_EXIT_CODE`) |

- `STATE_EXIT_CODES` is frozen and maps the 11 outcome state keys above (`passed` through `'not run'`) to those exit codes.
- `exitFor` accepts a state string or `{ overall?, state? }` (preferring `overall`, falling back to `state`) and defaults unrecognized or missing open states to `3`.
- `outcomeExitCode` and alias `exitCodeFor` require `ports.outcomeOverall` (throwing an unbound-port `Error` if omitted) and return `exitFor` of its result.

## Operations

Owned module: `src/runtime-exit.mjs`. Exports constants `STATE_EXIT_CODES` (frozen map) and `COMMAND_EXIT_CODE` (`2`).

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `exitFor` | `value` | Integer exit code | None | None |
| `outcomeExitCode` | `outcomes`, `options`, `ports={}` | Integer exit code | `ports.outcomeOverall` | Unbound-port `Error` |
| `exitCodeFor` | `outcomes`, `options`, `ports={}` | Integer exit code | `ports.outcomeOverall` | Unbound-port `Error` |

## Caller navigation

[PDD to Runtime seam](runtime-seam.prompt.md) binds `outcomeOverall` from `@promptdriven/runtime-client` on exported `outcomeExitCode` and `exitCodeFor`, and injects `exitFor` and `exitCodeFor` into `@promptdriven/runtime-client`.

<details><summary>Runtime interface</summary>

```json
{"kind":"native-only","status":"approved","prose_sha256":"bff373eaa00b6e61192a204b67a9a6687f0cefe68d0bfa2d027e0b7a9627b490","reason":"Provides PDD CLI exit-code constants and synchronous callback wrappers over Runtime outcome aggregation."}
```
</details>
