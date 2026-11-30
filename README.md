# PDD

**Write plain-Markdown prompts as source. Test and run them like real apps before coding. Prove every change with your coding agent.**

[![npm](https://img.shields.io/npm/v/@promptdriven/pdd?color=cb3837&label=npm)](https://www.npmjs.com/package/@promptdriven/pdd)
[![PyPI](https://img.shields.io/pypi/v/pdd-cli?color=blue&label=PyPI)](https://pypi.org/project/pdd-cli/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

[**Website**](https://promptdriven.ai) | [**Docs**](docs/index.md) | [**Usage Guide**](docs/USAGE.md) | [**CLI Reference**](docs/cli.md) | [**Releases**](https://github.com/promptdriven/pdd/releases)

## What PDD is

In **Prompt Driven Development (PDD)**, you write plain-Markdown prompts and user Stories first. Prompts are the source of truth for your owned modules, and Stories define what a person can do.

Before any code exists, the PDD interpreter tests your Stories and runs your prompts as live UIs, CLIs, or HTTP APIs so you can catch gaps early. Once you approve the behavior, your coding agent builds the code from the prompts and proves the real user path with `pdd prove`.

```mermaid
flowchart LR
  P["Prompt<br/>the source"] --> S["Story<br/>what a person can do"]
  S --> L["Lint & Test<br/>pdd lint · pdd test"]
  L --> T["Run Prompt<br/>pdd PROMPT.md"]
  T --> A["Review & Approve<br/>chat · GitHub PR"]
  A --> K["Build & Prove<br/>code · pdd prove"]
```

- **Prompts stay the source:** Describe rules, contracts, and user Stories in plain Markdown before generating code.
- **Catch gaps early:** Run fast offline checks (`pdd lint`) and hosted scenario tests (`pdd test`) while still in Markdown.
- **Try before coding:** Launch live UIs, CLIs, and HTTP APIs straight from a prompt (`pdd prompts/app.prompt.md`).
- **Prove real behavior:** Verify lint, native tests, and real user paths with `pdd prove` — or run verified issue-to-PR automation with `pdd autopilot`.
- **Works with your agent:** One `/pdd` skill (`$pdd` in Codex) and Prompt Interpreter MCP tools for **Claude Code**, **Codex**, **Gemini CLI**, and **Antigravity**.

## Install

You need [Node.js](https://nodejs.org) 22.16.0 or newer (`22.20.0+` for Autopilot) and [Git](https://git-scm.com). For hosted interpreter commands (`pdd test`, `pdd lint --remote`, and direct `pdd <PROMPT.md|STORY|.>` runs), also sign in with the [GitHub CLI](https://cli.github.com) (`gh auth login`) and request access at [promptdriven.ai/login](https://promptdriven.ai/login) (see [Access](#access)). PDD is tested on macOS and Linux.

Install with **npm** or **PyPI** (Python 3.9+):

```sh
# npm
npm install -g @promptdriven/pdd

# PyPI (Python)
pip install pdd-cli
# or: uv tool install pdd-cli  |  pipx install pdd-cli
```

Then set up your machine once and connect each repository:

```sh
pdd setup          # Install the /pdd skill globally and connect agent MCP tools
pdd --version      # Verify the installed 0.1.x version
cd your-repo
pdd init           # Add the 4-line PDD block and detect your project's test runner
```

1. `pdd setup` installs the `/pdd` skill globally for your coding agents and previews Prompt Interpreter MCP registration without editing any repository. Pass `--yes` to apply MCP setup without prompting, or `--skills-dir PATH` for a custom folder. (Prefer the `skills` CLI without MCP? Run `npx skills add promptdriven/pdd -g --skill pdd`.)
2. `pdd init` adds a short 4-line PDD block to `CLAUDE.md` (or `AGENTS.md`) and detects your language and test command.
3. `pdd doctor` checks Node, PATH conflicts, installed skills, MCP configs, and GitHub sign-in.

**Upgrade:**

- **npm installs:** Run `pdd upgrade` (or `pdd upgrade --main` for the latest `main` commit), then start a new agent chat.
- **PyPI installs:** Run `pip install -U pdd-cli && pdd setup` (or `uv tool upgrade pdd-cli` / `pipx upgrade pdd-cli`, then `pdd setup`).

See the [CLI reference](docs/cli.md#set-up-your-machine-and-repo) and [Usage guide](docs/USAGE.md#2-install) for Volta, pnpm, custom prefixes, and PATH conflict details.

> [!IMPORTANT]
> Install `@promptdriven/pdd` on npm or `pdd-cli` on PyPI. Do not run `npm install -g pdd`, `npm update -g`, or `pip install pdd` — both registries have unrelated packages named `pdd`.

## The PDD loop (your first Story in 5 minutes)

The names `my-story`, `tests/my-story.json`, and `NAME` are placeholders. Use names from your own project.

### 1. Ask your agent

Open **Claude Code**, **Codex**, **Gemini CLI**, or **Antigravity** in your repository and call `/pdd` (`$pdd` in Codex, or ask for the `pdd` skill by name):

```text
/pdd <the feature, bug, product plan, or small change in one or two sentences>
```

`/pdd` inspects your repository offline with `pdd status --json` and picks one of four modes:

| Mode | Use it for | Prompt & Story? |
|---|---|---|
| `product` | Map a multi-part product and shared contracts ([product reference](skills/pdd/references/product.md)) | Product map, plan & contracts |
| `bug` | Reproduce a defect with failing-first tests, fix root cause, and prove contrast | Update owning prompt if wrong; pure code bugs skip prompt edits |
| `feature` | Author prompt, Story, tests, and implementation for new or changed behavior | Yes — prompt, Story & tests before code |
| `small-change` | Non-product edits only (docs, CI, config, lockfiles, test maintenance) with zero owned/product files | None — skip prompts and Stories |

All canonical guides live in [`skills/pdd/references/`](skills/pdd/SKILL.md) and load on demand, including the [Prompting guide](skills/pdd/references/prompting.md), [Story guide](skills/pdd/references/stories.md), and [Verification guide](skills/pdd/references/verification.md).

For a `feature` or prompt-level `bug`, your agent writes these files before writing code:

| File | What it is |
|---|---|
| `prompts/NAME.prompt.md` | A prompt: the source of truth for one part of the program. |
| `user_stories/my-story.md` | A Story: one thing a person can do, with numbered acceptance criteria. |
| `tests/my-story.json` | The scenario tests for that Story. |
| `app-map.json` | Optional, only for multi-screen or timed UIs (single-screen UIs work with one plain-prose prompt). |

Review the Stories and changed prompts in chat or GitHub PR review. Expected values come from you and the Stories, not from observed code output.

### 2. Lint and test prompts

```sh
pdd lint
pdd test
```

`pdd lint` runs fast offline structural, SVG, and scenario checks with 0 AI calls and 0 network calls. `pdd test` runs every Story on the PDD interpreter (or name specific Stories, such as `pdd test my-story`). Output looks like this:

```text
Story        Test                    Result  Checks  Time
My story     tests/my-story.json     passed  20/20   41.4 s
Other story  tests/other-story.json  passed  34/34   89.1 s
Prompt tests (my-story): ✓ 2 of 2 criteria · 20/20 checks · 2 AI calls
Prompt tests (other-story): ✓ 5 of 5 criteria · 34/34 checks · 10 AI calls
Prompt tests: ✓ 7 of 7 criteria · 54/54 checks · 12 AI calls
2 of 2 stories passed.
Reports (anyone with a link can open it):
  my-story     https://…/r/…
  other-story  https://…/r/…
```

| You see | It means |
|---|---|
| `✓` | Every check passed. |
| `✗` / `FAILED` | A check failed. PDD shows the criterion, expected value, and actual answer. Usually the prompt needs a fix; a person decides expected values. |
| `REFUSED` / `no verdict` | A file rule or the AI service prevented a verdict. Read the reason and next step under the line. |
| `STOPPED` | One test step took more than 10 minutes and timed out. Make the step smaller. |
| `DRAFT` | A prompt is still a draft. A DRAFT pass is not an approval. |
| A report link | A shareable page showing each step, check, and answer. Anyone with the link can open it; it expires after 7 days. |

Exit codes: `0` passed, `1` check failed, `3` unknown or still running, `4` refused, `5` access or service unavailable.

### 3. Run prompts directly (try before coding)

Run any prompt, Story, or whole project (`.`) directly on the **Prompt Interpreter** before writing code — like running a script with `python script.py`:

| Your program | Command | What you do |
|---|---|---|
| A screen | `pdd prompts/app.prompt.md` or `pdd STORY` | Opens the Prompt Interpreter in your browser. On the **Screen** tab, click **Open the app** and use it. |
| A command line | `pdd prompts/todo.prompt.md add "Buy milk"` or `pdd STORY --cli` | Runs CLI args directly, or prints an `export PATH=…` line (`--cli`) so you can run your program's commands. |
| An HTTP API | `pdd STORY --serve PORT` | Serves your prompt's routes at `http://127.0.0.1:PORT`. Send requests with `curl`. Ctrl-C stops the server. |
| Anything else | `pdd STORY` or `pdd .` | On the **Form** tab, fill the fields and click **Run**. |

Examples for a CLI named `my-program` or an HTTP API with `/api/items`:

```sh
pdd my-story --cli
export PATH=/path/to/your-repo/.pdd/try/bin:"$PATH"
my-program --help
```

```sh
pdd my-story --serve 8091
curl http://127.0.0.1:8091/api/items
```

- **Budget:** A new Prompt Interpreter session starts with 400 AI calls. Raise it in the browser or run `pdd STORY --new --max-calls 600`.
- **Save a case:** Click **Save as test** in the browser, or run `pdd --save-last` after a `--cli` command.
- **Keep the link private:** Anyone with a Prompt Interpreter link can use it and spend its AI calls.
- **Stop it:** Sessions end after 24 hours, or sooner with `pdd --stop STORY`.
- **Ask your agent:** While `pdd STORY` runs in your terminal, the **Ask your agent** panel connects to your local Codex, Claude, or Gemini (`--agent NAME` to choose).

### 4. Review and approve prompts

When the behavior matches what you want, review the prompt diff in chat or on a GitHub pull request and reply in your own words. Questions and change requests keep the prompt in review. Agents never invent your decision or merge without explicit permission.

### 5. Build, prove, and open one PR

Your agent implements the code from the approved prompts, runs the native test suite against the real user path, runs `pdd lint --diff` and `pdd prove`, and verifies with an independent reviewer:

```sh
pdd lint --diff origin/main
pdd prove --base origin/main
```

- In interactive chat, your agent opens **one pull request** when you ask (multi-part product runs with `Through: prompt-pr` can stage a prompt PR first).
- The `pdd` CLI has no merge command. In manual workflows, ask your agent to merge under [Prompting guide §5](skills/pdd/references/prompting.md#5-expected-values-approvals-and-merges).

## Commands

| Command | What it does |
|---|---|
| `pdd setup [--yes] [--skills-dir PATH] [--upgrade]` | Install the `/pdd` skill globally and preview Prompt Interpreter MCP setup (`--upgrade` refreshes skills and registered MCP entries silently). |
| `pdd init` | Add the 4-line PDD block to `CLAUDE.md` (else `AGENTS.md`) and detect stack and test runner. |
| `pdd status [PATH...] [--changed] [--json]` | Compact offline overview of prompts, Stories, ownership, and `pdd.json` Feature Map. |
| `pdd lint [STORY...] [--diff [BASE]]` | Offline structural, SVG, scenario, and diff lint (0 AI, 0 network). Pass `--remote` for hosted lint. |
| `pdd prove [--base REF]` | Run offline lint, diff checks, repo tests, and `verify.paths` recipes (or `--test`/`--expect` bug contrast). |
| `pdd test [STORY...]` | Run Story tests on the PDD interpreter (`--files` previews uploads; `--read` reads saved results). |
| `pdd <PROMPT.md\|STORY\|.> [args...]` | Run prompts directly on the Prompt Interpreter (`--page`, `--cli`, `--serve PORT`, `--product`, `--stop`). |
| `pdd update [FILE...] [--branch] [--check]` | Inspect changed code against owning prompts offline. |
| `pdd upgrade [--main]` | Update global npm `@promptdriven/pdd` and refresh skills (PyPI users: `pip install -U pdd-cli && pdd setup`). |
| `pdd doctor [--json]` | Check Node, PATH conflicts, installed skills, MCP configs, and GitHub sign-in. |
| `pdd product status\|next\|start` | Track multi-part product plans and prepare scoped `/pdd` handoffs. |
| `pdd autopilot start\|stop\|status\|tick\|cluster\|eject\|investigate` | Run, schedule, inspect, plan, customize, and investigate headless Autopilot runs. |
| `pdd accounts` | Manage encrypted Codex and Claude logins in PDD Cloud and optional shell auto-switch. |
| `pdd help prompting` | Show the quick PDD authoring workflow and local guide paths. |

Run `pdd --help` for the overview, `pdd <command> --help` for full options, or read the [CLI reference](docs/cli.md).

## Key ideas

- **Prompt space before code space:** Your program starts in Markdown (`prompts/*.prompt.md`, `user_stories/*.md`, `tests/*.json`). Test, run, and approve it there before writing code.
- **Focused Stories:** Keep one clear user loop per Story (`<= 35` lines, `1–6` numbered acceptance criteria) with exact checks in its scenario JSON.
- **Small test steps:** Keep each step focused on one action or short run (10-minute server cap per step).
- **Human review:** New behavior requires review in chat or GitHub PR review (or an explicit Autopilot run); agents never invent your decision.
- **AI-call budgets:** Ceilings, not charges. Checks default to 12 calls/step (`18..1000`); new Prompt Interpreter sessions start at 400 calls (`--max-calls 1..1000`).
- **Deterministic fakes:** The interpreter never touches real databases or external services; prompts declare `<port>.<op>` ports and tests bind deterministic fakes ([Ports and CLI](skills/pdd/references/ports-and-cli.md)).
- **Scoped uploads:** `pdd test` uploads only Git-visible files needed by the selected Stories and blocks secret-like filenames (`pdd test --files` previews).

## Access

`pdd test`, `pdd lint --remote`, direct `pdd <PROMPT.md|STORY|.>` runs, and Try tools in `pdd mcp` use the hosted PDD interpreter with your GitHub login (`gh auth status`) once PDD Cloud approves your account. Sign up at [promptdriven.ai/login](https://promptdriven.ai/login) with that GitHub account; access activates within 1 minute of approval. For questions, [ask the team](https://github.com/promptdriven/pdd/issues/new?title=%5Baccess%5D%20Interpreter%20access%20for%20) with your GitHub login.

The `/pdd` skill and all local commands (`pdd setup`, `pdd init`, `pdd status`, `pdd lint`, `pdd prove`, `pdd doctor`, `pdd owner`, `pdd files`, `pdd update`) run 100% offline.

## Autopilot on your own repository

Autopilot automates bounded GitHub issue-to-PR workflows using `WORKFLOW.md` and playbooks loaded strictly from your trusted base branch (`origin/<base>`). For each unblocked issue, it triages, builds the change in an isolated Git worktree, verifies with `pdd lint --diff`, repo tests, and `pdd prove`, runs independent break-testing and blind code review, and opens one pull request.

- **`observe` mode (default):** Completes verification, break-testing, and review, opens the pull request, and waits for a person to merge.
- **`auto` mode:** Requires `mode: auto` committed in `WORKFLOW.md` on the base branch plus a cross-family blind reviewer, and merges on the exact verified commit once CI passes. Edits to protected files and required human reviews always wait for a person. A post-merge circuit breaker drops back to `observe` if base CI regresses.

Use a repository you own or can write to (fork first if needed), with **Node.js 22.20.0 or newer**.

1. Verify tools, GitHub login, and Git identity:

   ```sh
   node --version        # 22.20.0+ for Autopilot
   git --version
   gh auth login
   gh auth setup-git
   git config --global user.name "Your Name"
   git config --global user.email "you@example.com"
   pdd --version
   ```

2. Install and sign in to at least one coding agent (Codex, Claude Code, Gemini CLI, or Antigravity CLI `agy`). For `auto` mode, sign in to two providers from different model families so blind review runs cross-family.
3. Initialize your repository and optionally eject `WORKFLOW.md` to customize settings (`base`, `label`, `providers`, `trusted_users`, `protected_paths`, `mode`):

   ```sh
   cd your-repo
   pdd init
   pdd autopilot eject WORKFLOW.md
   ```

   Commit and push `WORKFLOW.md` (and any `.pdd/autopilot/*.md` overrides) to your base branch (`origin/<base>`). Leaving `trusted_users: []` trusts the repo owner and write-access collaborators.
4. Plan backlog dependencies and preview or run one bounded tick:

   ```sh
   pdd autopilot cluster
   pdd autopilot tick --issue 12 --dry-run
   pdd autopilot tick --issue 12
   ```

5. Start the runner, check status, or investigate post-merge health:

   ```sh
   pdd autopilot start --mode observe   # or: pdd autopilot start --mode auto (requires mode: auto in WORKFLOW.md)
   pdd autopilot status --json
   pdd autopilot investigate
   pdd autopilot stop
   ```

   Issues with the `pdd:autopilot` label get queue priority, and issues with open GitHub `blocked-by` parents wait until unblocked. When Autopilot needs a human decision, it posts a question on the issue and pauses until a trusted person replies. If the post-merge circuit breaker trips, run `pdd autopilot investigate`, fix the regression, and clear it with `pdd autopilot stop --clear-breaker`.

See the [CLI reference](docs/cli.md#autopilot-on-this-machine) for all options, protected paths, and safeguards.

## Cloud accounts

`pdd accounts` manages encrypted Codex and Claude logins in PDD Cloud so teams and Autopilot runs share capacity safely. Inside `pdd` and `pdd autopilot`, steps lease a ready account automatically, rotate when a usage window hits 100%, and never spend usage-reset credits. Plain terminal `codex` and `claude` sessions stay untouched unless you opt in with `pdd accounts auto on` (`pdd accounts auto off` turns it off). See [Cloud accounts](docs/cli.md#cloud-accounts) for security details and commands.

## When something goes wrong

| You see | What to do |
|---|---|
| `Your GitHub account does not have PDD interpreter access yet…` (exit 5) | Sign up at [promptdriven.ai/login](https://promptdriven.ai/login) with your `gh` GitHub account. See [Access](#access). |
| `PDD Cloud could not confirm your access. Try again in a minute.` (exit 5) | Wait one minute and retry the command. |
| `Please update pdd: …` | For npm installs, run `pdd upgrade`. For PyPI installs, run `pip install -U pdd-cli && pdd setup`. |
| `npm error code EEXIST` on `<prefix>/bin/pdd` | Remove the conflicting unscoped package: `npm uninstall -g pdd && npm install -g @promptdriven/pdd` (never `--force`). |
| `REFUSED` / `no verdict` (exit 3, 4 or 5) | Read the reason under the line and run `pdd lint` first. See [Stories and scenario JSON](skills/pdd/references/stories.md). |
| `FAILED` (exit 1) | Read the failed check and report. A person decides expected values. |
| `UNKNOWN` or `Still running` (exit 3) | Run `pdd test --read` later; do not resend the same check. |
| `STOPPED … took more than 10 minutes` | Split the test step into smaller steps and re-run. |
| `This Try session is busy.` | Wait for the current Prompt Interpreter command to finish. |
| `The runtime is busy` (exit 5) or `Too many Try links are open.` | Wait a few minutes or close unused sessions with `pdd --stop STORY`. |
| `This Try has ended` | Session hit its call limit or 24-hour TTL; run `pdd STORY --new`. |
| `Refusing --mode auto: trusted … sets mode: observe` or active circuit breaker | Commit `mode: auto` to `WORKFLOW.md` on your base branch, or run `pdd autopilot investigate` and `pdd autopilot stop --clear-breaker` after fixing a regression. |
| `pdd --version` prints an older or unexpected version | Another `pdd` comes first on PATH. Run `pdd doctor` (or `"$(npm prefix -g)/bin/pdd" --version`) for the exact fix line. |

The [Usage guide](docs/USAGE.md#13-troubleshooting) has more.

## Report a problem

Follow [docs/ISSUES.md](docs/ISSUES.md) (your agent can follow it too):

1. Run `pdd --version` (must print `0.1.` and a number).
2. Search [open issues](https://github.com/promptdriven/pdd/issues) and comment if your issue already exists.
3. Otherwise fill the [issue form](https://github.com/promptdriven/pdd/issues/new?template=bug.yml) with one problem, exact command, and output (never paste tokens, Prompt Interpreter links, or private code).

## Links

- [Website](https://promptdriven.ai) · [npm `@promptdriven/pdd`](https://www.npmjs.com/package/@promptdriven/pdd) · [PyPI `pdd-cli`](https://pypi.org/project/pdd-cli/)
- [Documentation](docs/index.md): [Usage guide](docs/USAGE.md), [Workflows](docs/workflows.md), [CLI reference](docs/cli.md), and [Prompting guide](skills/pdd/references/prompting.md).
- [`skills/pdd/SKILL.md`](skills/pdd/SKILL.md): the `/pdd` skill and on-demand guides (`skills/pdd/references/`).
- [Release notes](https://github.com/promptdriven/pdd/releases).
- [Contributing](CONTRIBUTING.md).

## License

[MIT](LICENSE).
