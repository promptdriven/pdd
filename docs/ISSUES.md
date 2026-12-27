# File an issue for pdd

Use this guide to file a bug report or feature request for `pdd` itself: the Rust `pdd` CLI (`pdd draw`, `pdd lint`, `pdd prove`, `pdd doctor`, `pdd setup`, `pdd update`, `pdd accounts`, `pdd metrics`, `pdd autopilot`), the `/pdd` and `/autopilot` skills, `pdd install herdr`, the Prompt Interpreter (`pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd lint --remote`, and the Prompt Interpreter MCP tools in `pdd mcp`), or these docs.

Filing a clear, reproducible, well-verified issue is one of the highest-impact contributions you can make. Maintainers — and PDD's autonomous workflow (`/autopilot`), once triaged and approved — can turn a crisp issue into a reviewed pull request without extra back-and-forth when it has grounded facts and concrete verification criteria. Most issues are filed by people or coding agents alongside their users, so each step is written as an instruction either can follow.

- **Suspected security vulnerability?** Do not file a public issue. Report credential leaks, approval-gate bypasses, unexpected network/credential access, or other security issues privately through the [GitHub private advisory form](https://github.com/promptdriven/pdd/security/advisories/new) or `security@promptdriven.ai` (see [`SECURITY.md`](https://github.com/promptdriven/pdd/blob/main/SECURITY.md)).
- For a bug in your own project, use `/pdd` (`$pdd` in Codex).
- For Prompt Interpreter access, see [Access](../README.md#access).
- Planning to implement the issue yourself? Include a target date per [Claiming an Issue](../CONTRIBUTING.md#claiming-an-issue-target-date-required).

**Agent:** follow the steps in order. Ground every fact in real command output or direct input from the person. Never invent a version, command output, file path, or behavior. When you do not know a fact, ask the person.

## 1. Check scope, version, and duplicates first

### Check security routing, `PRD.md`, and `product/plan.md` alignment

Read `PRD.md` (when present in the repository) and [`product/plan.md`](https://github.com/promptdriven/pdd/blob/main/product/plan.md#product-decisions) (`## Product Decisions`) before filing:

- **Suspected security or credential vulnerability:** keep it out of public issues and use the [GitHub private advisory form](https://github.com/promptdriven/pdd/security/advisories/new) or `security@promptdriven.ai` per [`SECURITY.md`](https://github.com/promptdriven/pdd/blob/main/SECURITY.md).
- **Belongs in `promptdriven/pdd`:** non-security bugs and enhancements in the `pdd` CLI, offline checks, local runtime/account clients (`pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd lint --remote`, `pdd mcp`, `pdd accounts`), bundled skills, prompts, Stories, launchers, and public docs. If a Prompt Interpreter command fails and you are unsure whether the cause is the local client or the hosted service, report it here with `pdd -VV` and exact output so maintainers can triage and route it.
- **Outside this repository:** changes to hosted service internals (interpreter servers, hosted credential storage, usage accounting, billing dashboards), bugs inside third-party agent CLIs (Codex, Claude Code, Antigravity, Gemini CLI), or bugs in your own application. For hosted-service security or credential concerns, still use the private advisory form or `security@promptdriven.ai`.
- **For feature requests and enhancements:** prefer extending an existing command or flag over proposing a new top-level verb, flag, or file format. Call out explicitly if your proposal introduces a new contract, changes a default, or alters privacy/approval rules (those require a maintainer decision).

### Check your `pdd` version and host health

Required for bug reports and helpful for enhancements:

```sh
pdd --version
pdd -VV
pdd doctor
```

| `pdd --version` prints | What to do |
|---|---|
| `0.2.` (or `0.1.`) and a number | Continue to duplicate search below. |
| `pdd, version 0.0.` and a number | This is the retired Python `pdd` (`0.0.x`). Do not file an issue here. Install the current Rust `pdd` package from [Install](../README.md#install). |
| `command not found` | `pdd` is not installed. Follow [Install](../README.md#install). |

If `pdd` is installed and `pdd --version` still prints `pdd, version 0.0.x`, the old Python binary comes first on your `PATH`. See [Two pdd commands on one machine](TROUBLESHOOTING.md#two-pdd-commands-on-one-machine) (also linked from [USAGE.md](USAGE.md#3-if-you-have-the-old-python-pdd)).

If your version is older than the latest release, run `pdd update` first and re-run the failing command. Report the bug only if it persists.

### Search docs and open issues (avoid duplicates)

1. Check [Troubleshooting](TROUBLESHOOTING.md), [Known limits](USAGE.md#12-known-limits), and the [Prompting guide](../skills/pdd/references/prompting.md). If a fix is listed there, apply it first.
2. Search open issues with 2 or 3 keywords from the error message, command, or feature area:

   ```sh
   gh issue list -R promptdriven/pdd --state open --search "serve 404"
   ```

3. If an open issue already covers the same problem or request, add a comment instead of opening a duplicate. Follow steps 2, 3, and 5 for comments too (collect only missing grounded facts, scrub secrets, and get the person's confirmation before posting):

   ```sh
   gh issue comment 123 -R promptdriven/pdd --body-file /tmp/pdd-comment.md
   ```

4. If unsure whether it is the same issue, open a new issue and write `Maybe related to #123` in the body.

## 2. Collect grounded facts

### For bug reports

Run these commands and copy verbatim output:

```sh
pdd -VV
pdd doctor
node -v      # needed for npm launcher, hosted interpreter calls, and Client JIT (requires >= 22.16.0)
uname -sr    # on macOS, also run: sw_vers -productVersion
```

Then collect:

- **The goal:** what you set out to do, in one sentence.
- **The exact command:** the exact command that failed.
- **The verbatim output and exit code:** full output copied as text, plus the exit code (`echo $?` immediately after the command).
- **Expected behavior & how to verify:** what should happen instead, AND the concrete command, Story, or check that proves the fix works (what "done" looks like).
- **Runtime link or run ID:** the report link printed by `pdd test` (`https://…/r/…`), or a request ID printed by `pdd`. For an Autopilot or metrics issue, include the issue number and the output of `pdd autopilot --json`, `pdd metrics --window 24h --json`, and `git --version`.
- **Smallest reproducible example:** the smallest repo or file shape that reproduces the problem (for example, one plain-English `.prompt.md`, one Story with 2 criteria, and its scenario JSON). `pdd test --files` lists the exact files a check uploads.
- **Suspected cause or proposed direction (optional):** if you have a hypothesis or preferred scope, include supporting evidence (such as file and line), kept separate from observed facts.
- **Agent:** the agent name and version (Claude Code, Codex, Antigravity, Gemini CLI), or `"none"` when run directly in a terminal.

A report link (`…/r/…`) shows the steps, checks, and answers of a check, and anyone with the link can open it — include it only when the person agrees. **Never paste a Prompt Interpreter session link (`…/s/…`)** — anyone with that link can access the session and spend its AI calls.

### For feature requests and enhancements

Collect:

- **Problem or goal:** the concrete user or agent workflow that is blocked or painful today, grounded with real command output when applicable.
- **PRD & scope alignment:** how it fits `product/plan.md` (`## Product Decisions`) — and `PRD.md` when present — and whether it extends an existing command/flag or requires a new public contract or default.
- **Expected behavior & how to verify:** crisp acceptance criteria (what "done" looks like) and exact commands, Stories, or assertions that prove the feature works.
- **Proposed direction / scope (optional):** suggested UX/CLI shape, affected prompts or crates (if known), alternatives considered, and explicit non-goals.

## 3. Remove secrets and personal data

Issues and comments are public. Inspect every line before posting and remove:

- tokens, passwords, API keys, and any output of `gh auth token`;
- Prompt Interpreter session links (`…/s/…`) and private chat links;
- private repository names, internal hostnames, links to private repos, and private source code;
- personal data (PII): names, emails, and home paths containing a username (write `~/my-app`, not `/Users/ana/my-app`).

## 4. Write a crisp title and structured body

File one problem or one cohesive enhancement per issue. If you found two unrelated issues, file two issues and cross-link them.

- **Bug title:** prefix with `[Bug] ` and say what you ran and what failed in plain words (do not put a guessed cause or proposed fix in the title).
- **Enhancement title:** prefix with `[Enhancement] ` and state the concrete user-visible capability or outcome.
- **Separate facts from hypotheses:** under **What happened**, record only observed output and behavior. Put guesses, code pointers, or design ideas under **Suspected cause or proposed direction (optional)** — even a finding in `crates/` is still a hypothesis until verified.
- **Self-claiming?** Fill in the optional **Target date** field (`YYYY-MM-DD`) and brief plan, and post a short claim comment after submitting so your claim is visible in the thread and a maintainer can assign the issue to you; see [Claiming an Issue](../CONTRIBUTING.md#claiming-an-issue-target-date-required). Leave it blank if you are only filing the issue.

### Bug report headings

Match the [bug report form](https://github.com/promptdriven/pdd/issues/new?template=bug.yml):

~~~markdown
### pdd version and doctor output
Output of `pdd --version` (or `pdd -VV`) and relevant lines from `pdd doctor`.

### What you did
What you set out to do in one sentence, followed by the exact command:
```sh
the exact command
```

### What happened
```
the verbatim output
```
Exit code: N

### Expected behavior & how to verify
What should happen instead, and the exact command, Story, or test that proves the fix works.

### Runtime link or run ID
Report link (`.../r/...`, only with consent) or request ID. For an Autopilot or metrics issue, include the issue number, `pdd autopilot --json` (scrub home paths containing a username to `~/...`), `pdd metrics --window 24h --json`, and `git --version`. Write "none" if none.

### Smallest reproducible example
Smallest repo or file shape that reproduces the problem.

### Suspected cause or proposed direction (optional)
Optional hypothesis (with file and line evidence), preferred scope, or constraints.

### OS
The OS and its version.

### Node version
Output of `node -v` (or "not installed" for an offline Rust CLI issue).

### Agent
The agent and its version, or "none".

### Target date (optional — only if claiming)
Leave blank unless you are claiming this issue (`YYYY-MM-DD`, a 1-line plan, and a short claim comment after submitting so your claim is visible in the thread for maintainer assignment).

### Before you submit
Check each box (`- [x]`) only after verifying it:
- [ ] I searched the open issues and checked Troubleshooting / product scope to avoid duplicates.
- [ ] All versions, commands, and outputs above come from real runs (no invented facts).
- [ ] The text has no tokens, Prompt Interpreter session links (`.../s/...`), private repo links, or personal data.
~~~

### Feature / enhancement headings

Match the [feature request form](https://github.com/promptdriven/pdd/issues/new?template=feature.yml):

~~~markdown
### Problem or goal
The concrete user or agent workflow that is blocked or painful today, grounded with real command output if applicable.

### PRD & scope alignment
How this aligns with `product/plan.md` (`## Product Decisions`) — and `PRD.md` when present — and whether it extends an existing command/flag or changes a public contract/default.

### Expected behavior & how to verify
Concrete acceptance criteria (what "done" looks like) and exact commands, Stories, or tests that prove the change works.

### Proposed direction / scope (optional)
Suggested UX/CLI shape, affected prompts or crates (if known), alternatives considered, and non-goals.

### pdd version
Output of `pdd --version` if relevant (for example `0.2.11`).

### Target date (optional — only if claiming)
Leave blank unless you are claiming this issue (`YYYY-MM-DD`, a 1-line plan, and a short claim comment after submitting so your claim is visible in the thread for maintainer assignment).

### Before you submit
Check each box (`- [x]`) only after verifying it:
- [ ] I searched the open issues and checked `product/plan.md` (and `PRD.md` when present) alignment.
- [ ] I included clear acceptance criteria and how to verify the change.
- [ ] The text has no tokens, Prompt Interpreter session links (`.../s/...`), private repo links, or personal data.
~~~

## 5. Confirm and file the issue

Show the person the title and scrubbed body, and file only after they confirm. Write the body to a file outside the repo, then run:

```sh
gh issue create -R promptdriven/pdd --title "<the title>" --body-file /tmp/pdd-issue.md
```

Share the issue URL `gh` prints (`gh issue create` omits `--label` so any contributor can file without triage permissions; maintainers add labels during triage). Without `gh`, use the [bug report form](https://github.com/promptdriven/pdd/issues/new?template=bug.yml) (applies `bug`), the [feature request form](https://github.com/promptdriven/pdd/issues/new?template=feature.yml) (applies `enhancement`), or the [issue chooser](https://github.com/promptdriven/pdd/issues/new/choose).

## Examples

### A good bug report

This illustrative example shows the structure of a clear report (not a live issue; replace bracketed placeholders with verbatim output from your real run and tick `- [x]` only on a real report).

Title: `[Bug] pdd --serve answers 404 for a GET route declared in my prompt`

~~~markdown
### pdd version and doctor output
```
<verbatim output of pdd -VV, starting with PDD CLI: 0.2.11>
```
Relevant `pdd doctor` lines:
```
<relevant verbatim lines from pdd doctor, with home paths scrubbed to ~/>
```

### What you did
I served my HTTP API prompt locally in one terminal and requested the route declared in its Interface table from a second terminal.

Terminal 1:
```sh
pdd my-story --serve 8091
```

Terminal 2:
```sh
curl -i http://127.0.0.1:8091/api/items
```

### What happened
```
HTTP/1.1 404 Not Found
<verbatim response headers and body from curl -i>
```
Exit code of curl: 0. The prompt declares `GET /api/items` under `## Interface` in `<details>`, and `pdd test my-story` passes.

### Expected behavior & how to verify
- `GET http://127.0.0.1:8091/api/items` returns `HTTP/1.1 200 OK` with the JSON items list declared in the prompt, matching `pdd test my-story`.
- Verify by running `pdd my-story --serve 8091` on the single-route fixture and confirming `curl -i http://127.0.0.1:8091/api/items` returns `200` and the expected JSON payload, plus an automated test covering single-route prompts.

### Runtime link or run ID
none

### Smallest reproducible example
A repo with one plain-English prompt declaring a single route `GET /api/items` inside `<details>`, one Story with 1 criterion, and `tests/my-story.json`.

### Suspected cause or proposed direction (optional)
Single-route prompts may be missed by the HTTP route matcher in `crates/pdd-runtime` or `@promptdriven/runtime-client`; I have not tested a two-route prompt. Keep existing `--serve` flags and `127.0.0.1` binding unchanged.

### OS
macOS 15.3

### Node version
v22.16.0

### Agent
none (typed directly in terminal)

### Before you submit
- [ ] I searched the open issues and checked Troubleshooting / product scope to avoid duplicates.
- [ ] All versions, commands, and outputs above come from real runs (no invented facts).
- [ ] The text has no tokens, Prompt Interpreter session links (`.../s/...`), private repo links, or personal data.
~~~

### A good feature request

This illustrative example shows the structure of a clear enhancement request (not a live proposal; tick `- [x]` only on a real issue).

Title: `[Enhancement] Support a --quiet summary mode in pdd doctor`

~~~markdown
### Problem or goal
In CI logs and shell hooks, `pdd doctor` prints the full multi-line diagnostic table on every run, and `pdd doctor --help` currently exposes only `--json`. Goal: let scripts print only the final health summary line (or actionable issue lines when unhealthy) while keeping existing exit codes.

### PRD & scope alignment
Aligns with `product/plan.md` (`## Product Decisions`): extends the existing read-only `pdd doctor` command with zero new top-level verbs, changed defaults, or extra network calls. Proposes one new CLI flag (`--quiet`), so calling it out explicitly for a maintainer decision.

### Expected behavior & how to verify
- `pdd doctor --quiet` prints only the existing final status line on exit `0` (for example `Healthy: no actionable issues found.` or `Setup incomplete: ...`), or prints only actionable issue lines and the final status line on exit `1`, leaving default `pdd doctor` and `pdd doctor --json` unchanged.
- Verify with:
  1. `cargo test --locked -p pdd-setup` covering healthy (exit `0`), incomplete-setup/advisory (exit `0`), and unhealthy (exit `1`) `pdd doctor --quiet` outputs.
  2. Building `pdd-cli` (`cargo build --locked -p pdd-cli`), verifying `./target/debug/pdd doctor --quiet` preserves the same exit code as `./target/debug/pdd doctor` on the same machine while printing only the compact summary (or actionable issues), confirming `--quiet` appears in `./target/debug/pdd doctor --help` and `docs/cli.md`, and running `cargo test --locked -p pdd-cli --test docs` to verify help-catalog and `docs/cli.md` parity.

### Proposed direction / scope (optional)
Update `product/plan.md` first, then update `prompts/cli/doctor.prompt.md` and its Story/tests in Prompt Space before wiring `--quiet` alongside `--json` in `crates/pdd-cli` and `crates/pdd-setup`. Non-goal: changing the `pdd doctor --json` schema or default human output.

### pdd version
0.2.11

### Before you submit
- [ ] I searched the open issues and checked `product/plan.md` (and `PRD.md` when present) alignment.
- [ ] I included clear acceptance criteria and how to verify the change.
- [ ] The text has no tokens, Prompt Interpreter session links (`.../s/...`), private repo links, or personal data.
~~~

### A bad issue (what to avoid)

Title: `pdd test broken, retry bug in runtime bridge`

```
pdd does not work. The retry code is wrong. Also running prompts is slow,
and the README has a typo. My token is ghp_… if you need it.
```

What is wrong:

- The title asserts a guessed cause instead of observed behavior.
- The body omits the version, command, exact output, exit code, and expected behavior / verification steps.
- It mixes three unrelated issues into one report.
- It leaks a token. Never paste a token — if one is ever posted, revoke it immediately.
