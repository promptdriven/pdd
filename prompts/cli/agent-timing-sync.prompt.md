# Agent time upload

After a hosted `pdd test`, sends the repository's new coding-agent turns to PDD Cloud as numbers only, so the website can show prompt time and code time per repository.

People must never see a slower or failed `pdd test` because of this upload, and the website must never get text, code or the same turn twice.

**In short**
- Starts when a hosted `pdd test` finishes.
- Limits: one request with at most `500` turns, a `4`-second upload timeout, a `3`-second limit for reading logs, and up to `20000` remembered turn keys.
- When it fails: nothing is shown and the exit code does not change; the unsent turns go next time.

![Inputs, outputs and dependencies of cli/agent-timing-sync](agent-timing-sync.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `sync_agent_turns` | `{ cwd: path, env, token?: text, home: path }` | `{ outcome: "skipped" \| "nothing_new" \| "uploaded" \| "failed", count?: int }` | — | `agent-timing.scan_agent_turns`, `fs.read`, `fs.write`, `http.post` |
| `repo_slug` | `{ repo_root: path }` | `{ slug: text }` | — | `fs.read` |

## External ports

- `fs.read`
- `fs.write`
- `http.post`

## Dependencies

- [Coding-agent active time](agent-timing.prompt.md)

</details>

## Sending one test's agent time

Ana runs `pdd test` in `~/work/pdd_cloud`, whose `origin` is `https://github.com/promptdriven/pdd_cloud.git`. The test finishes with exit code `0`. The sync finds the repository root, names it `promptdriven/pdd_cloud`, and reads `3` new turns. It sends them in one `POST` to `https://accounts.promptdriven.ai/v2/runtime/agent-turns` with her `gh` token. PDD Cloud answers `200`, so the sync remembers the three keys in `~/.pdd/agent-timing-state.json`. **The next `pdd test` sends only turns that were not sent before.**

### `sync_agent_turns`

**Sends new turns once and never changes the result of `pdd test`.**

The address is `PDD_ACCOUNTS_URL`, else `PDD_BYOK_API_URL`, else `https://accounts.promptdriven.ai`. The body is `{ "turns": [...] }` with each turn's id, repository, agent, phase, start, end, active seconds and token counts. Turns go oldest first. A turn key is `<session_id>::<turn_id>`. Only keys from an answer in the `200` range are remembered. The state file keeps the newest `20000` keys with mode `0600`.

It sends nothing when:

- `PDD_TELEMETRY` is `0`, `false`, `off` or `no` (any case) → `skipped`, and no log is read
- there is no `gh` token → `skipped`
- no folder at or above `cwd` holds `.git` → `skipped`
- every turn was sent before → `nothing_new`
- the request fails, times out or gets an answer outside the `200` range → `failed`, and the turns stay unsent

### `repo_slug`

**The repository name is the `owner/name` of the `origin` GitHub remote, else the folder name.**

It reads the remote from the repository's Git config, and for a worktree from the main repository's config. For example: `git@github.com:promptdriven/pdd.git` gives `promptdriven/pdd`, and a repository with no remote in `~/work/notes` gives `notes`.
