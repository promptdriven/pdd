# Agent time upload

After a hosted `pdd test`, sends the repository's new coding-agent turns to PDD Cloud as numbers only, so the website can show prompt time and code time per repository.

People must never see a slower or failed `pdd test` because of this upload, and the website must never get text, code or the same turn twice.

**In short**
- Starts when a hosted `pdd test` finishes.
- Limits: logs are read while the test runs (at most `10` seconds); after the test it waits at most `1.5` seconds; one request with at most `500` turns; up to `20000` remembered turn keys.
- When it fails: nothing is shown and the exit code does not change; the unsent turns go next time.

![Inputs, outputs and dependencies of cli/agent-timing-sync](../../.pdd/cards/cli/agent-timing-sync.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `sync_agent_turns` | `{ cwd: path, env, token?: text, home: path, hosted_check_submitted: bool }` | `{ outcome: "skipped" \| "nothing_new" \| "uploaded" \| "failed", count?: int }` | — | `agent-timing.scan_agent_turns`, `fs.read`, `fs.write`, `http.post` |
| `accounts_endpoint` | `{ env }` | `{ url?: text }` | — | — |
| `repo_slug` | `{ repo_root: path }` | `{ slug?: text }` | — | `fs.read` |

## External ports

- `fs.read`
- `fs.write`
- `http.post`

## Dependencies

- [Coding-agent active time](agent-timing.prompt.md)

</details>

## Sending one test's agent time

Ana runs `pdd test` in `~/work/pdd_cloud`, whose `origin` is `https://github.com/promptdriven/pdd_cloud.git`. While the hosted check runs, the sync reads her `gh` token, names the repository `promptdriven/pdd_cloud`, and finds `3` new turns. The runner submits the check to the Prompt Interpreter, which accepts it, so the runner marks it as a hosted check. The test finishes with exit code `1`. The sync sends the three turns in one `POST` to `https://accounts.promptdriven.ai/v2/runtime/agent-turns`. PDD Cloud answers `200` within the `1.5` seconds, so the sync remembers the three keys in `~/.pdd/agent-timing-state.json`. **The next `pdd test` sends only turns that were not sent before.**

### `sync_agent_turns`

**Sends new turns once, only after a real hosted check, and never changes the result of `pdd test`.**

It starts when the test starts and reads the logs while the test runs. Everything that touches the network or the home folder runs in that background work; after the test, `pdd` only waits for it. After the test it sends only when the runner really submitted a hosted check and the Prompt Interpreter accepted it; a passed or failed check both count. An offline or local-only run, or a check that was never accepted, sends nothing. After the test it waits at most `1.5` seconds for the logs and the upload together, then gives up quietly.

The address comes from `accounts_endpoint`. The upload never follows a redirect, so the token cannot reach another address. Only one upload at a time reads and writes the sent list: it takes the lock file `~/.pdd/agent-timing-state.lock`, and when another run holds it, this run sends nothing. A lock older than `30` seconds is left over from a stopped run and is taken over. The sent list is read again under the lock, and it is saved only when the `1.5` seconds have not run out; PDD Cloud stores a turn sent twice once. The body is `{ "turns": [...] }` with each turn's id, repository, agent, phase, start, end, active seconds and token counts. Turns go oldest first. A turn key is `<session_id>::<turn_id>`. Only keys from an answer in the `200` range are remembered. The state file keeps the newest `20000` keys with mode `0600`.

It sends nothing when:

- `PDD_TELEMETRY` is `0`, `false`, `off` or `no` (any case) → `skipped`, and no log is read
- the address is not safe → `skipped`
- there is no `gh` token → `skipped`
- no folder at or above `cwd` holds `.git` → `skipped`
- the repository has no GitHub `origin` → `skipped`
- the runner did not submit a hosted check → `skipped`
- the logs were not read within the `1.5` seconds → `skipped`
- every turn was sent before → `nothing_new`
- another upload holds the lock → `skipped`
- the request fails, times out, is redirected or gets an answer outside the `200` range → `failed`, and the turns stay unsent

### `accounts_endpoint`

**The GitHub token only goes to an `https://` address, or to plain `http://` on this machine.**

The address is `PDD_ACCOUNTS_URL`, else `PDD_BYOK_API_URL`, else `https://accounts.promptdriven.ai`. Plain `http://` is allowed only for `127.0.0.1`, `localhost` and `[::1]`. An address with a user name, password, query or fragment, or any other scheme, gives no address. For example: `http://127.0.0.1:18080` is allowed, and `http://accounts.example.com` is not.

### `repo_slug`

**The repository name is the `owner/name` of the `origin` GitHub remote, or nothing.**

It reads the remote from the repository's Git config, and for a worktree from the main repository's config. It accepts `https://github.com/<owner>/<name>`, `git@github.com:<owner>/<name>` and `ssh://git@github.com/<owner>/<name>`, with an optional `.git`, and drops any user name, password, query or fragment. Any other remote, such as a local folder or another host, gives no name, and then nothing is sent. For example: `https://x-access-token:secret@github.com/promptdriven/pdd.git` gives `promptdriven/pdd`, and `/srv/git/team/project.git` gives nothing.
