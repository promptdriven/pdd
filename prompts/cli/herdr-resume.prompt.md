# Herdr pane resume commands

Chooses the command Herdr uses to reopen a PDD agent pane.

Reopening through PDD gives the agent a fresh gateway session and restores the same conversation. Herdr needs only the agent name and conversation ID.

**In short**
- Starts when a PDD agent in a Herdr pane identifies its conversation.
- The restore command has four arguments.
- Missing pane information or an unusable ID yields no command.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/herdr-resume](../../.pdd/cards/cli/herdr-resume.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resume_argv` | `{ agent: "claude" \| "codex" \| "agy", session_id?: text, herdr_env?: text, socket_path?: text, pane_id?: text }` | `{ resume_argv: text[] \| null }` | — | — |

</details>

## Reopen the same conversation

Sam runs `pdd claude` in a Herdr pane. Claude starts the conversation `claude-42`. PDD reports the command to reopen it. On restart, Herdr can reopen the pane through PDD.

### `resume_argv`

**A PDD agent with a known conversation in a Herdr pane offers Herdr a command to resume that conversation.**

- For `claude` and `claude-42`, return `["pdd", "claude", "--resume", "claude-42"]`.
- For `codex` and `codex-42`, return `["pdd", "codex", "resume", "codex-42"]`.
- For `agy` and `agy-42`, return `["pdd", "agy", "--conversation", "agy-42"]`.

Return `{"resume_argv": null}` unless `herdr_env` is exactly `"1"` and both `socket_path` and `pane_id` are present and nonempty. An absent or empty conversation ID also yields `null`. Reject IDs starting with a hyphen or containing an apostrophe, whitespace, or control characters. The four arguments together may occupy at most `8192` UTF-8 bytes. Keep the ID exactly as supplied. Forward no other launch arguments, settings, or credentials.
