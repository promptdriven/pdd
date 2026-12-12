# Coding-agent active time

Reads the local session logs of Claude Code, Codex and Antigravity (AGY) for one repository and turns them into prompt-time and code-time turns, as numbers only.

The website shows how long a person spent on prompts and on code in each repository. Wrong rules here inflate that time with breaks and waits, hide agent work in other account folders, or count other repositories, so every chart built on it is wrong.

**In short**
- Starts when a hosted `pdd test` finishes and the sync asks for the repository's turns.
- Limits: logs changed in the last `7` days, a silent gap over `5` minutes counts `0`, at most `500` turns, files over `256` MiB skipped.
- When it finds nothing: no logs, no matching folder or no changed file in a session gives an empty list, never an error.

![Inputs, outputs and dependencies of cli/agent-timing](agent-timing.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `scan_agent_turns` | `{ repo_root: path, repo_slug: text, home: path, env, now_ms: int, budget_ms: int }` | `{ turns: AgentTurn[] }` | — | `fs.list`, `fs.read` |
| `parse_session` | `{ agent: "claude-code" \| "codex" \| "agy", content: text, repo_root: path, workspace_at? }` | `{ turns: RawTurn[] }` | — | — |
| `finish_session` | `{ session_id: text, agent, repo_slug: text, turns: RawTurn[] }` | `{ turns: AgentTurn[] }` | — | — |
| `classify_path` | `{ path: text }` | `{ phase: "prompt" \| "code" }` | — | — |

`AgentTurn` is `{ session_id, turn_id, repo_slug, agent, phase, started_at, ended_at, duration_seconds, input_tokens, output_tokens }`. `RawTurn` is one prompt with its step times, changed files and token counts.

## External ports

- `fs.list`
- `fs.read`

</details>

## One morning of agent work

At 09:00 Ana asks Claude Code in `~/work/pdd_cloud` to add a line to `prompts/greet.prompt.md`. The agent reads the file, edits it and answers at 09:00:08. She goes to a meeting. At 10:30 she asks for the code change, and the agent edits `src/greet.py` from 10:30:00 to 10:30:04. At 10:31 she asks a question, and the agent answers in 1 second without changing a file. The scan finds three turns: `8` seconds of prompt time, then `4` and `1` seconds of code time. **Only the time the agent is working counts; the 90-minute meeting counts `0`.**

## Finding the logs for one repository

### `scan_agent_turns`

**Reads every account's log folders and keeps only sessions that ran inside the repository.**

| Agent | Folders it reads | How a session belongs to the repository |
|---|---|---|
| Claude Code | `projects` under every `~/.claude*` folder and under `$CLAUDE_CONFIG_DIR` | The folder name is the repository path with every character that is not a letter or a digit replaced by `-`. A folder for a sub-folder of the repository counts only when its log records a working folder inside the repository. |
| Codex | `~/.codex/sessions`, `$CODEX_HOME/sessions`, and `sessions` folders under `~/.local/state/pdd/codex-*` | The working folder the session records (at the start and at each turn) is the repository or a folder inside it. |
| AGY | `~/.gemini/antigravity-cli` and each `~/.local/state/pdd/agy-runtime/<session>/home/.gemini/antigravity-cli` | AGY's `history.jsonl` records each prompt with its folder. A transcript prompt matches the history entry within `5` seconds, and that folder is inside the repository. |

Only log files changed in the last `7` days are read. It stops reading new files after `budget_ms` and returns what it has. For example: `~/work/pdd_cloud` maps to the Claude folder `-Users-ana-work-pdd-cloud`, and the sibling folder `-Users-ana-work-pdd-cloud-tools` is read only if its log says it ran inside `~/work/pdd_cloud`.

The result keeps the newest `500` turns by end time, with one entry for each session and turn id.

## Reading each agent's log

### `parse_session`

**A turn starts at a prompt a person sent and ends at the agent's last step before the next prompt.**

- Claude Code saves tool results as `user` lines. They are agent steps, not prompts. Lines marked `isMeta`, local `/command` lines and `!bash` lines are skipped. A `<task-notification>` line is an agent step. Any other text a person sent, including pasted text, is a prompt.
- Codex: a turn runs from `task_started` to `task_complete` (or `turn_aborted`). A user message that comes just before `task_started` gives the turn its start time.
- AGY: a step whose source starts with `USER` is a prompt. Model and system steps are agent steps.

Changed files come from edit tools (`Edit`, `Write`, `MultiEdit`, `NotebookEdit`, `apply_patch`, Codex `FileChange`, AGY `write_to_file` and `replace_file_content`) and from shell commands that write files: redirection with `>` or `>>`, `tee`, in-place `sed` or `perl`, the target of `cp` or `mv`, and file names in scripts that write files. Reading a file is not a change. A file outside the repository does not count. Tokens are the input and output counts the log records, counted once per model message.

## From log lines to turns

### `finish_session`

**Active time is the time between the prompt and the agent's steps; a silent gap over 5 minutes counts `0` and splits the turn.**

A turn with a silent gap becomes two or more turns. The later parts get the ids `<turn_id>#2`, `#3` and so on, and the token counts stay on the first part. A part with no length is dropped. For example: steps at `0`, `10` and `20` seconds, then nothing until `321` seconds and a last step at `331` seconds, give two turns of `20` and `10` seconds. A gap of exactly `300` seconds still counts.

The phase comes from the files the turn changed: more prompt files than code files means `prompt`; otherwise `code`, so a tie is `code`. A turn that changed no file takes the phase of the next turn in the same session that did. If none follows, it takes the phase of the previous one. A session that never changed a file gives no turns. There is no time limit per turn: a long working turn is kept whole.

### `classify_path`

**A changed file is prompt work when it is a PDD prompt, Story or runtime test file.**

Paths under `prompts/`, `user_stories/`, `stories/` or `tests/runtime/`, files ending in `.prompt.md`, and `architecture.json` or `.pddrc` are `prompt`. Every other file is `code`. For example: `user_stories/greet.md` is `prompt`, and `src/greet.py` and `README.md` are `code`.
