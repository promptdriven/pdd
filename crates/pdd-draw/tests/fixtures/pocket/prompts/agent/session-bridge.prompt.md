# Local agent session bridge

Pocket lets a developer answer the coding agents on their computers from a phone, and this module on the computer prepares each question that goes out and applies each answer that comes back.

**Why:** Ordinary terminal tabs and raw API keys must never leave the computer. A chat reply must never approve a command or overwrite an answer that the developer typed at the desk.

![Inputs, outputs and dependencies of agent/session-bridge](session-bridge.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `publish_attention` | `{ session_id: text, computer_id: text, item_id: text, agent: text, project: text, kind: text, raw_text: text, command?: text, unclear_action?: boolean, created_at: text }` | `{ ok, message?, error? }` | `unsupported_agent`, `invalid_kind`, `empty_preview`, `missing_command` | `local_store.get`, `local_store.put` |
| `deliver_action` | `{ action_id: text, session_id: text, item_id: text, action_type: text, reply_text?: text, now: text }` | `{ ok, outcome?, already_applied?, audit_entry?, reason?, kept_reply_text?, error? }` | `session_not_found`, `terminal_only`, `action_kind_mismatch`, `empty_reply`, `unexpected_reply_text`, `invalid_action_type` | `local_store.get`, `local_store.put` |
| `mark_answered_locally` | `{ session_id: text, item_id: text }` | `{ ok, session?, error? }` | `session_not_found`, `item_mismatch` | `local_store.get`, `local_store.put` |

In the answers, `message` is an [AttentionPublishMessage](../../contracts/attention.md#attentionpublishmessage), `audit_entry` is a [LocalActionLog](../../contracts/attention.md#localactionlog) and `session` is an [AgentSession](../../contracts/attention.md#agentsession).

## Shared state

- `agent_sessions` — `r/w` — [AgentSession](../../contracts/attention.md#agentsession) records
- `agent_audit` — `r/w` — [LocalActionLog](../../contracts/attention.md#localactionlog) records

## External ports

- `local_store.get`
- `local_store.put`

## Dependencies

- [AgentSession](../../contracts/attention.md#agentsession)
- [LocalActionLog](../../contracts/attention.md#localactionlog)
- [AttentionPublishMessage](../../contracts/attention.md#attentionpublishmessage)

</details>

## What may leave the computer

The bridge connects only five coding agents: `codex`, `claude`, `agy`, `cursor` and `gemini`. **Ordinary shells (`bash`, `zsh`, `fish`, `powershell`), SSH sessions and local editors are never listed, saved or forwarded.**

**Pocket never adds a permanent allow rule.** Every session has `0` of them, before and after every operation.

Each operation answers yes (`ok: true`) or no (`ok: false` with one code in `error`). A no saves nothing. Blank means missing, `null`, or empty after trimming.

### `publish_attention`

**A coding agent on this computer stops and needs the developer.** It asks a question, wants permission for a command, has finished or has failed. The bridge masks every secret that it recognizes, in the text and in the command, before anything leaves the computer. It says yes and gives back the [message](../../contracts/attention.md#attentionpublishmessage) for the relay, which is Pocket's server. The preview of the message is the masked text.

| In the text | Goes out as |
|---|---|
| a token that starts with `sk-`, `ghp_`, `gho_` or `github_pat_` | `[REDACTED]` |
| an AWS access key: `AKIA` and then 16 uppercase letters or digits | `[REDACTED]` |
| `Bearer <token>` | `Bearer [REDACTED]` |

A token is a run of the letters `A` to `Z` and `a` to `z`, digits, `_`, `-` and `.`. So spaces, quotes and marks such as `?` stay in place: `Use key sk-test12345 with Bearer tok_abc?` goes out as `Use key [REDACTED] with Bearer [REDACTED]?`. Ordinary code, file paths and plain questions stay readable.

An action is unclear when the computer cannot show the exact command. Such a permission request goes out with no command (`null`), so the phone can never show it for approval.

The bridge remembers each agent [session](../../contracts/attention.md#agentsession), a new one last in the list. The session now waits on this item, and nobody has answered at the desk yet. After a finished or failed run it waits on nothing.

It says no to bad input, checked in this order:

- an agent that is not one of the five → `unsupported_agent`
- a kind that the message cannot have → `invalid_kind`
- a blank text → `empty_preview`
- a `permission` request with a clear action and a blank command → `missing_command`

## What comes back from the phone

### `deliver_action`

**The relay hands over one phone action: a chat reply, Allow once or Deny.** The bridge applies it to the waiting session one time, and the session then waits on nothing. The bridge writes one [entry](../../contracts/attention.md#localactionlog) in its audit log, the record of every phone action that it applied. It says yes with the outcome `Delivered` and the new log entry, and `already_applied: false` tells that this was the first time.

**Only Allow once grants permission, and only for the one command that waits.** A chat reply and a Deny grant nothing, and the log entry says which it was.

Read the table from top to bottom: the first true row gives the answer. Rows 1, 3 and 4 are not refusals (`ok: true`), but they apply nothing and save nothing.

| # | Case | Answer |
|---|---|---|
| 1 | the audit log already has this action id | the outcome `Delivered` again, with `already_applied: true` and the saved log entry |
| 2 | no session has this id | no: `session_not_found` |
| 3 | the developer already answered at the desk | the outcome `Already answered`, with the reason `Already answered at your desk. Your draft text was kept.` The reply text comes back as the kept reply text (`null` when there was none). |
| 4 | the session does not wait on this item | the outcome `Failed`, with the reason `This item is no longer waiting for input.` |
| 5 | the waiting action is unclear | no: `terminal_only` |
| 6 | a `reply` when the session does not wait on a `question`, or `allow_once` or `deny` when it does not wait on a `permission` | no: `action_kind_mismatch` |
| 7 | in this order: a `reply` with a blank text; `allow_once` or `deny` whose reply text is not `null` or missing; any other action type | no: `empty_reply`; `unexpected_reply_text`; `invalid_action_type` |

## The developer answers at the desk first

### `mark_answered_locally`

**The developer typed the answer in the terminal before a phone reply arrived.** The session is marked as answered at the desk, and it still remembers its item. So a late phone reply comes back with the developer's text. The bridge says yes and gives back the session.

It says no to an unknown session id → `session_not_found`, and then when the session does not wait on this item → `item_mismatch`.
