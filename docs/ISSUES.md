# Report a problem with pdd

Use this guide to report a problem with `pdd` itself: the Rust `pdd` CLI, `pdd draw`, `pdd lint`, `pdd prove`, the `/pdd` and `/autopilot` skills, `pdd install herdr`, `pdd metrics`, `pdd accounts`, the Prompt Interpreter (`pdd test`, `pdd run`, `pdd lint --remote`, and the Prompt Interpreter MCP tools in `pdd mcp`), or these docs. Most issues are filed by coding agents alongside their users, so each step is written as an instruction an agent can follow.

For a bug in your own project, use `/pdd` (`$pdd` in Codex). For Prompt Interpreter access, see [Access](../README.md#access).

**Agent:** do the steps in order. Get each fact from a command or from the person. Never invent a fact. When you do not know a fact, ask the person.

## 1. Check the pdd version and host health

```sh
pdd --version
pdd -VV
pdd doctor
```

| `pdd --version` prints | What to do |
|---|---|
| `0.2.` (or `0.1.`) and a number | Go to step 2. |
| `pdd, version 0.0.` and a number | This is the retired Python `pdd` (0.0.x). Do not file an issue here. Install the current Rust `pdd` package from [Install](../README.md#install). |
| `command not found` | `pdd` is not installed. Follow [Install](../README.md#install). |

If `pdd` is installed and `pdd --version` still prints `pdd, version 0.0.x`, the old Python binary comes first on your `PATH`. See [Two pdd commands on one machine](TROUBLESHOOTING.md#two-pdd-commands-on-one-machine) (also linked from [USAGE.md](USAGE.md#3-if-you-have-the-old-python-pdd)).

If your version is older than the latest release, run `pdd update` first and re-run the failing command. Report the problem only if it persists.

## 2. Look for the problem first

1. Check [Troubleshooting](TROUBLESHOOTING.md), [Known limits](USAGE.md#12-known-limits), and the [Prompting guide](../skills/pdd/references/prompting.md). If a fix is listed there, apply it first.
2. Search open issues with 2 or 3 words from the error message or command:

   ```sh
   gh issue list -R promptdriven/pdd --state open --search "serve 404"
   ```

3. If an open issue describes the same problem, add a comment instead of opening a duplicate. Follow steps 3, 4, and 7 for comments too (collect only missing facts, scrub secrets, and get the person's confirmation before posting):

   ```sh
   gh issue comment 123 -R promptdriven/pdd --body-file /tmp/pdd-comment.md
   ```

4. If unsure whether it is the same problem, open a new issue and write `"Maybe the same problem as #123"` in the body.

## 3. Collect the facts

Run these commands:

```sh
pdd -VV
pdd doctor
node -v      # needed for npm launcher, hosted interpreter calls, and Client JIT (requires >= 22.16.0)
uname -sr    # on macOS, also run: sw_vers -productVersion
```

Then collect:

- **The goal.** What the person set out to do, in one sentence.
- **The command.** The exact command that failed.
- **The output.** The full output, copied verbatim as text, plus the exit code (`echo $?` immediately after the command).
- **The link or ID.** The report link printed by `pdd test` (`https://…/r/…`), or a request ID printed by `pdd`. For an Autopilot or metrics issue, include the issue number and the output of `pdd autopilot --json`, `pdd metrics --window 24h --json`, and `git --version`.
- **The expected result.** What the person expected to see.
- **The smallest example.** The smallest repo or file set that reproduces the issue (for example, one plain-English `.prompt.md`, one Story with 2 criteria, and its scenario JSON). `pdd test --files` lists the exact files a check uploads.
- **The agent.** The agent name and version (Claude Code, Codex, Antigravity, Gemini CLI), or `"none"` when run directly in a terminal.

A report link shows the steps, checks, and answers of a check, and anyone with the link can open it — include it only when the person agrees. **Never paste a Prompt Interpreter session link (`…/s/…`)** — anyone with that link can use the session and spend its AI calls.

## 4. Remove secrets and private data

An issue or comment is public. Inspect every line before posting and remove:

- tokens, passwords, API keys, and any output of `gh auth token`;
- Prompt Interpreter session links (`…/s/…`) and private chat links;
- links to private repos and private source code;
- personal data: names, emails, and home paths containing a username (write `~/my-app`, not `/Users/ana/my-app`).

## 5. Write the title

Write what fails for the person in plain words:

- Say what the person ran and what they observed.
- Do not put a guessed cause in the title.
- Do not put a proposed fix in the title.

## 6. Write the body

Report one problem per issue. If you found two problems, file two issues and cross-link them.

Use these headings (matching the [issue form](https://github.com/promptdriven/pdd/issues/new?template=bug.yml)):

~~~markdown
### pdd version
Output of `pdd -VV` (and relevant lines from `pdd doctor`).

### What you did
What the person set out to do in one sentence, followed by the exact command:
```sh
the command
```

### What happened
```
the exact output
```
Exit code: N

### What you expected
What the person expected to see.

### Runtime link or run id
Report link, request ID, or `pdd autopilot --json` / `pdd metrics` output. Write "none" if none.

### Smallest example
Smallest repo or file shape that reproduces the problem.

### OS
The OS and its version.

### Node version
Output of `node -v` (or "not installed" if reporting an offline Rust CLI issue).

### Agent
The agent and its version, or "none".

### Suspected cause
Only when you have a hypothesis. State why you suspect it.
~~~

Keep facts and hypotheses separate:

- Under **What happened**, record only observed output and behavior.
- Put hypotheses under **Suspected cause** with supporting evidence. Even a finding in `crates/` is still a suspected cause — name the file and line.

## 7. File the issue

Show the person the title and body and file only after they confirm. Write the body to a file outside the repo, then run:

```sh
gh issue create -R promptdriven/pdd --title "<the title>" --body-file /tmp/pdd-issue.md
```

Share the issue URL `gh` prints. Without `gh`, use the [issue form](https://github.com/promptdriven/pdd/issues/new?template=bug.yml).

## A good example

This example illustrates a clear report (not a live issue).

Title: `pdd run --serve answers 404 for a GET route declared in my prompt`

~~~markdown
### pdd version
pdd 0.2.0
PDD interpreter: a1b2c3d4

### What you did
I ran my HTTP API prompt locally and requested the route declared in its Interface table.
```sh
pdd run my-story --serve 8091
curl -i http://127.0.0.1:8091/api/items
```

### What happened
```
HTTP/1.1 404 Not Found
```
Exit code of curl: 0. The prompt declares `GET /api/items` under `## Interface` in `<details>`, and `pdd test my-story` passes.

### What you expected
HTTP 200 with the JSON items list returned for `GET /api/items`, matching `pdd test my-story`.

### Runtime link or run id
none

### Smallest example
A repo with one plain-English prompt declaring a single route `GET /api/items` inside `<details>`, one Story with 1 criterion, and `tests/my-story.json`.

### OS
macOS 15.3

### Node version
v22.16.0

### Agent
none (typed directly in terminal)

### Suspected cause
Single-route prompts may not match the HTTP route matcher in `crates/pdd-runtime` or `@promptdriven/runtime-client`; I have not tested a two-route prompt.
~~~

## A bad example

Title: `pdd test broken, retry bug in runtime bridge`

```
pdd does not work. The retry code is wrong. Also running prompts is slow,
and the README has a typo. My token is ghp_… if you need it.
```

What is wrong:

- The title asserts a guessed cause instead of observed behavior.
- The body omits the version, command, exact output, exit code, and expected result.
- It mixes three unrelated problems into one issue.
- It leaks a token. Never paste a token — if one is ever posted, revoke it immediately.
