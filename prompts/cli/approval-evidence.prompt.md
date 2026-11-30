# Approval evidence from a native chat

Reads native Codex or Claude session logs to extract a user's post-gate reply and session ID for a caller's journal and status record. Captures read-only evidence only, without authorizing gates, mutating files, or launching agents.

## Dependencies

- [Public boundary](public-boundary.prompt.md): Node built-ins only; no services or private runtime dependencies.
- [Prompting guide](../../skills/pdd/references/prompting.md): authoring standard.

## Domain decisions

> [!IMPORTANT]
> Records evidence of a user turn and never authorizes gate advancement. The caller owns the current gate, decision semantics, persistence, and explicit approval authority; genuine `"I approve"` text and freshness never prove the agent displayed the gate or received consent.

```mermaid
flowchart TD
  Req["Validate stage, gate time, decision"] -->|Invalid| Inv["Return invalid request"]
  Req -->|Valid| Disc["Discover native sessions for worktree"]
  Disc -->|Unreadable or over-depth| Unread["Refuse session unreadable"]
  Disc -->|Zero matches| NotFound["Refuse session not found"]
  Disc -->|Multiple sessions| Ambig["Refuse session ambiguous"]
  Disc -->|One session| Parse["Parse snapshot and filter user turns"]
  Parse -->|Malformed record| Unread
  Parse -->|No eligible turn| Missing["Refuse user message missing"]
  Parse -->|Found| Ok["Return latest untrimmed turn"]
```

### Request validation and port precedence

Record origins: `request` holds `{ stage, gateAskedAt, decision, ignorePrefixes? }`; `stage` holds `{ agent, root, startedAt, endedAt, sessionId? }`; optional `ports` holds `{ fs, home, env, codexHome, claudeConfigDir, now }`.

- `request.decision` is `'approve'` or `'changes'`; `stage.agent` is `'codex'` or `'claude'`; `stage.root` is an absolute worktree path.
- `stage.startedAt`, `stage.endedAt`, and `request.gateAskedAt` are finite epoch ms satisfying `stage.startedAt <= stage.endedAt <= now` and `stage.startedAt <= request.gateAskedAt <= now`.
- `stage.startedAt` and `stage.endedAt` inclusively bound when the native session started (not when its later approval chat must end).
- Optional `stage.sessionId` (when `pdd` started the chat with that ID or Herdr reported it) restricts matching to that session's files only.
- `ports` defaults to Node `fs/promises`, OS home, `process.env`, and `Date.now`. Native root precedence: explicit `ports.codexHome`/`ports.claudeConfigDir` > `ports.env` (`CODEX_HOME`/`CLAUDE_CONFIG_DIR`) > `ports.home` default. Never probe other accounts or homes on failure.

### Session discovery and uniqueness

- Skip files whose last write time precedes `stage.startedAt` (Codex folders can hold gigabytes).
- Skip symlinks and refuse over-depth discovery (`session_unreadable`) rather than silently truncating.
- Missing discovery directories mean zero matches; incomplete/unreadable discovery refuses (`session_unreadable`) rather than discarding unreadable files to manufacture uniqueness.
- Files sharing the same session ID (resumed session) count as one session. Never match Codex subagent rollouts (`thread_source: "subagent"`, `parent_thread_id`, or `source.subagent` object).
- `readApprovalEvidence` requires one matching session for the exact worktree and start window: zero matches returns `session_not_found`; multiple distinct sessions return `session_ambiguous` even if only one has a user reply.
- `findNativeSessions` applies the exact same `stage`, `ports`, and matching rules, returning distinct `[{ id, startedAt }]` (empty when none match) and throwing code `session_unreadable` on incomplete discovery.
- Metadata and messages come from the same read snapshot; malformed complete records refuse (`session_unreadable`); an unterminated final line is an in-progress write and never evidence.

### Native identity and user-message extraction

| Agent | Discovery location | Identity | Eligible user records | Exclusions |
|---|---|---|---|---|
| `codex` | Recursive `rollout-*.jsonl` under `<codexRoot>/sessions` (`<home>/.codex`) | `session_meta` UUID `id`, exact `cwd`, start `timestamp` | `response_item` (`type: "message"`, `role: "user"`, string or `input_text`/`text` blocks) and `event_msg` (`type: "user_message"`, string `message`); outer `timestamp` dates turn | Wrapper-only `<environment_context>` or `<permissions instructions>` (including whitespace-separated complete wrappers; incomplete wrapper or non-wrapper suffix counts as user text); text starting with `# AGENTS.md instructions for ` or `# AGENTS.md instructions` + `<INSTRUCTIONS>` |
| `claude` | Direct `*.jsonl` under `<claudeRoot>/projects/<escaped cwd>` (`<home>/.claude`; every non-ASCII-alphanumeric char in `cwd` escaped to `-`) | First main record with UUID `sessionId`, `cwd`, `timestamp` (no `session_meta`; later conflicting identity invalidates file) | `type: "user"` with `message.role: "user"`, matching session/`cwd`, string or `text` content | `isMeta`, `isSidechain`, tool-result-only, `subagents` dirs, `isCompactSummary`, `isVisibleInTranscriptOnly`; if `origin` exists, anything except `origin.kind: "human"` (`task-notification`, `peer`); text starting with `<task-notification>`, `<system-reminder>`, or `<local-command-` |

- Join text blocks with newlines; blank-only text is not evidence. Wrapper-only detection runs in linear time in message length (even with repeated tags before user text).
- Ignore messages starting (after stripping leading whitespace) with `[Request interrupted` or any prefix in optional `request.ignorePrefixes` (used by `pdd` for self-sent change requests).
- Accept finite epoch ms or parseable date strings; message timestamp must be strictly after `request.gateAskedAt` and at or before `ports.now()`. Exclude assistant, developer, tool, and system records.
- Pick the latest eligible user turn (ties pick the later file record); return `userMessage` untrimmed and return no other file contents.
- `readApprovalEvidence` never prints, writes files, launches agents, grants a decision, or throws ordinary fs/parse errors; failures return `{ ok: false, code, message }` with one plain, newline-free diagnostic.

## Operations

Module: `src/approval-evidence.mjs`.

| Operation | Input | Output | Calls | Error codes |
|---|---|---|---|---|
| `readApprovalEvidence` | `{ stage, gateAskedAt, decision, ignorePrefixes? }`, optional `ports` | `Promise<{ ok: true, decision, agent, sessionId, userMessage, userMessageAt } \| { ok: false, code, message }>` | None | `invalid_request`, `session_not_found`, `session_ambiguous`, `session_unreadable`, `user_message_missing` |
| `findNativeSessions` | `stage`, optional `ports` | `Promise<Array<{ id: string, startedAt: number }>>` | None | `session_unreadable` |
