---
kind: native-only
reason: live Unix domain socket and provider session events
---
# Send a resume command to Herdr

Records the PDD launch command for the current Herdr pane.

Herdr 0.9.5 and later can use the recorded command when restoring a pane. The agent can keep running if the socket is unavailable.

**In short**
- Starts when a PDD wrapper has a conversation ID and Herdr pane details.
- A pending pane gets up to six attempts, spaced 500 ms apart.
- Socket failures are silent.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/herdr-resume-socket](../../.pdd/cards/cli/herdr-resume-socket.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Port | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `report_resume` | Agent, conversation ID and Herdr pane environment | No output | — | `resume_argv`, local Unix socket |

## Dependencies

- [Herdr pane resume commands](herdr-resume.prompt.md#resume_argv)

</details>

## A pane is ready to restore

Sam opens `pdd claude` in `pane-1` with `HERDR_ENV=1`. The launcher uses `HERDR_SOCKET_PATH` and `HERDR_PANE_ID` from the pane environment. Claude starts `claude-42`. **The launcher reports the conversation in the background so the pane can reopen through PDD.**

The request is one newline-terminated JSON object. For Sam it carries `id: "pdd:claude:123"`, `method: "pane.report_agent_session"`, and `params: { "pane_id": "pane-1", "source": "pdd:claude", "agent": "claude", "seq": 123, "resume_argv": ["pdd", "claude", "--resume", "claude-42"] }`. Each report gets a sequence number based on Unix time in nanoseconds. Its attempts reuse the same number. Reads and writes have a 500 ms timeout. The launcher sends the command only when all three Herdr environment values and the conversation ID allow one.

## When a report cannot be saved

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| Herdr replies with `error.code: "resume_not_accepted"` | The agent keeps running | Try again after 500 ms, for up to six total attempts |
| The socket is missing, the reply is invalid, or Herdr returns another error | The agent keeps running | End this report silently |
| The launcher runs on a platform without Unix sockets | The agent keeps running | Skip the report |

## Check a real pane

1. In Herdr 0.9.5 or later with agent restore enabled, open one pane for each PDD agent and send a prompt. Check that each pane records its corresponding PDD command and conversation ID.
2. Restart Herdr while the panes are open. Check that each pane starts through PDD and reopens the conversation.
