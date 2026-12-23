# Recover a hosted check in a sandbox

Help a developer rerun a hosted check when the sandbox blocks creation of the default runtime state directory.

A raw filesystem error leaves the developer guessing whether the service received a Check.

**In short**
- A developer runs `pdd test` in a sandbox.
- A blocked default directory stops the run before submission with exit `5`.
- The diagnostic names `PDD_STATE_DIR` and explains where to put state.

![Inputs, outputs and dependencies of cli/runtime-state-recovery](../../.pdd/cards/cli/runtime-state-recovery.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `describe_check` | `{ home: text, override?: text, failure?: { syscall: text, path: text, code: text } }` | `{ exit_code: int, guidance: text, submitted: bool }` | — | — |

</details>

## A writable place for state

Maya runs `pdd test` with a read-only home. The client cannot create `~/.pdd/runtime`. She sets `PDD_STATE_DIR` to a private writable directory outside her repository. Her passing Story runs on the next attempt.

### `describe_check`

Maya gets the outcome for one valid, uncached hosted check with passing assertions. With no startup failure the Check is submitted (`submitted: true`), exits `0` and adds no guidance (`""`), including with a writable override.

Only unhandled filesystem failures at startup enter this decision. Explicit usage errors retain their own status.

**A startup failure means `submitted: false` and exit `5`.**

When the override is absent or empty and `mkdir` or `chmod` fails at `<home>/.pdd/runtime`, any directory beneath it or its `<home>/.pdd` parent with `EACCES`, `EPERM`, `EROFS` or `ENOENT`, give this guidance on stderr in place of the raw error:

`Cannot create ~/.pdd/runtime. Set PDD_STATE_DIR to a writable directory outside this repository and rerun.`

Use the same guidance for other hosted commands with this directory setup error. Keep the command’s existing output format. For any other startup failure return empty guidance and keep the original diagnostic. Never retry automatically or suggest reading a Check that was never submitted.
