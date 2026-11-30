# PDD

## What PDD is

In PDD, you write prompts and Stories first. Prompts are the source of truth for your owned modules; Stories describe what a person can do. The PDD interpreter runs prompts with an AI before any code exists so you can test and try the behavior early. Then your coding agent writes the code from the approved prompts and proves the real user path with `pdd prove`.

```mermaid
flowchart LR
  P["Prompt<br/>the source"] --> S["Story<br/>what a person can do"]
  S --> L["Lint & Test<br/>pdd lint · pdd test"]
  L --> T["Run Prompt<br/>pdd PROMPT.md"]
  T --> A["Review & Approve<br/>chat · GitHub PR"]
  A --> K["Build & Prove<br/>code · pdd prove"]
```

PDD is the `pdd` command and one `/pdd` skill (`$pdd` in Codex, `/pdd` in Claude Code) with on-demand references for your coding agent. In interactive workflows, you approve changed prompts in chat or GitHub PR review and authorize pull requests. An explicit `mode: auto` setting in trusted `WORKFLOW.md` on the base branch can delegate ordinary Autopilot gates and merges; edits to `protected_paths` and required human reviews still need a person.

## Install

You need [Node.js](https://nodejs.org) 22.16.0 or newer (22.20.0+ for Autopilot), [Git](https://git-scm.com), and the [GitHub CLI](https://cli.github.com) signed in with `gh auth login`. Install Codex, Claude Code, Gemini CLI or Antigravity CLI to run PDD with your coding agent. Without `--agent`, pdd selects the first ready agent in that order. Remote `pdd test`, `pdd lint --remote`, and direct `pdd <PROMPT.md|STORY|.>` execution need access to the PDD interpreter (see [Access](#access)). PDD is tested on macOS and Linux.

```sh
npm install -g @promptdriven/pdd
pdd setup
pdd --version
cd your-repo
pdd init
```

1. `npm install -g @promptdriven/pdd` installs the `pdd` command.
2. `pdd setup` installs the global `/pdd` skill into `~/.agents/skills`, `~/.claude/skills` (cleaning marked retired skills and skipping duplicates when a Claude Code plugin is installed), and `~/.gemini/config/skills`, and previews Prompt Interpreter MCP registration for detected Codex, Claude Code, Gemini, and Antigravity configs without editing any repository. Pass `--yes` to confirm previewed MCP registration without prompting, or `--skills-dir PATH` for a custom skill folder.
3. If you prefer another skills installer, `npx skills add promptdriven/pdd -g --skill pdd` installs the `/pdd` skill globally (without MCP registration).
4. `pdd --version` prints `0.1.56`. When an installed skill is older than pdd, it prints the update command on stderr.
5. `pdd init` adds a 4-line PDD block to `CLAUDE.md` (else `AGENTS.md`) inside a repository and detects its language and test command without editing root `.gitignore` (`.pdd/.gitignore` is managed automatically).

To update a global npm or Volta installation and its `.pdd-skill.json`-marked user skill in one step, run `pdd upgrade` (or `pdd upgrade --main` for the pinned `main` commit), then start a new agent chat. `pdd upgrade` installs `@promptdriven/pdd@<version>` from npm first with a GitHub tag fallback (using Volta's `npm` without `--prefix` on Volta installs), guards against mutating Git checkouts, PyPI `pdd-cli`, `pnpm`, `npx`, or local `node_modules` installs, and prints `npx skills add promptdriven/pdd -g --skill '*'` when unmarked copies are older. When a global install prints `npm error code EEXIST` on `<prefix>/bin/pdd`, remove the conflicting unscoped `pdd` package with `npm uninstall -g pdd && npm install -g @promptdriven/pdd`.

> [!IMPORTANT]
> Do not run `npm install -g pdd` or `npm update -g`. The npm registry has a different package with the name `pdd`.

## The PDD loop (your first Story in 5 minutes)

The names `my-story`, `tests/my-story.json` and `NAME` are placeholders. Your names come from your project.

### 1. Ask your agent

Open your coding agent in your repo and invoke the single `/pdd` skill (`$pdd` in Codex, `/pdd` in Claude Code):

```text
/pdd <the feature, bug, product plan, or small change in one or two sentences>
```

`/pdd` inspects the repo offline with `pdd status --json` and routes your request cleanly across four modes:

| Mode | Use it for | Prompt & Story? |
|---|---|---|
| `product` | Map a multi-part product and shared contracts ([product reference](skills/pdd/references/product.md)) | Product map, plan & contracts |
| `bug` | Reproduce a defect with failing-first tests, fix root cause, and prove contrast | Update owning prompt if wrong; pure code bugs skip prompt edits |
| `feature` | Author prompt, Story, tests, and implementation for new or changed behavior | Yes — prompt, Story & tests before code |
| `small-change` | Non-product edits only (docs, CI, config, lockfiles, test maintenance) with zero owned/product files | None — skip prompts and Stories |

All canonical guides live inside [`skills/pdd/references/`](skills/pdd/SKILL.md) (loaded on demand), including the [Prompting guide](skills/pdd/references/prompting.md), [Story guide](skills/pdd/references/stories.md), and [Verification guide](skills/pdd/references/verification.md).

For a `feature` or prompt-level `bug`, the agent writes these files before implementation:

| File | What it is |
|---|---|
| `prompts/NAME.prompt.md` | A prompt: the source of one part of the program. |
| `user_stories/my-story.md` | A Story: one thing that a person can do, with numbered acceptance criteria. |
| `tests/my-story.json` | The scenario tests of that Story. |
| `app-map.json` | Optional, only for multi-screen or timed UIs (single-screen UIs work with one plain-prose prompt). |

You read the Stories and review changed prompts in chat or GitHub PR review. Expected values come from you and the Stories, not from observed code output.

### 2. Lint and test prompts

```sh
pdd lint
pdd test
```

`pdd lint` runs fast offline structural, SVG, and scenario checks with 0 AI calls and 0 network calls. `pdd test` runs the tests of every Story on the PDD interpreter (name specific Stories like `pdd test my-story` to scope it). The output has this shape:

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
| `✗` / `FAILED` | A check failed. pdd shows the criterion, expected value, and actual answer. Usually the prompt is wrong, and your agent fixes it. A person decides expected values. |
| `REFUSED` / `no verdict` | A file rule or the AI service prevented a verdict. Read the reason and next step under the line. |
| `STOPPED` | One test step took more than 10 minutes, and the server stopped it. Make the step smaller. |
| `DRAFT` | A prompt is still a draft. A DRAFT pass is not an approval. |
| A report link | A page with each step, check, and answer. Anyone with the link can open it; it expires after 7 days. |

Checks show `✓` when all passed and `✗` when a check failed. Exit codes: `0` passed, `1` check failed, `3` unknown or still running, `4` refused, `5` access or service unavailable.

### 3. Run prompts directly (try before coding)

Run any prompt, Story, or whole project (`.`) directly with `pdd` on the **Prompt Interpreter** before writing code — just like running a script with `python script.py`.

| Your program | Command | What you do |
|---|---|---|
| A screen | `pdd prompts/app.prompt.md` or `pdd STORY` | Opens the Prompt Interpreter in your browser. On the **Screen** tab, click **Open the app**, then use it. |
| A command line | `pdd prompts/todo.prompt.md add "Buy milk"` or `pdd STORY --cli` | Runs CLI args directly, or prints an `export PATH=…` line (`--cli`) so you can run your program's commands. |
| An HTTP API | `pdd STORY --serve PORT` | Serves your prompt's routes at `http://127.0.0.1:PORT`. Send requests with `curl`. Ctrl-C stops the server. |
| Anything else | `pdd STORY` or `pdd .` | On the **Form** tab, fill the fields and click **Run**. |

For a CLI named `my-program`, or an API with `/api/items`:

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
- **Save a case:** Click **Save as test** in the Prompt Interpreter, or run `pdd --save-last` after a `--cli` command.
- **Keep the link private:** Anyone with a Prompt Interpreter link can use it and spend its AI calls.
- **Stop it:** Sessions end after 24 hours, or sooner with `pdd --stop STORY`.
- **Ask your agent:** While `pdd STORY` runs in your terminal, the Prompt Interpreter's **Ask your agent** panel connects to your local Codex, Claude, or Gemini (`--agent NAME` to choose).

### 4. Review and approve prompts

When the behavior matches what you want, review the prompt diff your agent shows in chat (or on a GitHub pull request) and reply in your own words. Questions and change requests keep the prompt in review. Agents never invent your decision or merge without explicit permission.

### 5. Build, prove, and open one PR

Your agent implements the code from the approved prompts, runs the native test suite against the real user path, runs `pdd lint --diff` and `pdd prove`, and verifies with an independent fresh verifier/reviewer:

```sh
pdd lint --diff origin/main
pdd prove --base origin/main
```

- In interactive chat, your agent opens **one pull request** only when you ask (the only exception is a multi-part product run explicitly configured with `Through: prompt-pr` or `pdd product start RUN --through prompt-pr`, which stages a prompt PR first).
- The `pdd` CLI has no merge command. In manual workflows, ask your agent to merge under [Prompting guide §5](skills/pdd/references/prompting.md#5-expected-values-approvals-and-merges).

## Commands

| Command | What it does |
|---|---|
| `pdd setup [--yes] [--skills-dir PATH] [--upgrade]` | Install laptop-wide `/pdd` skill and preview Prompt Interpreter MCP setup (`--upgrade` refreshes skills and registered MCP entries silently). |
| `pdd init` | Add the 4-line PDD block to `CLAUDE.md` (else `AGENTS.md`) and detect stack/tests. |
| `pdd status [PATH...] [--changed] [--json]` | Compact offline overview of prompts, Stories, ownership, and `pdd.json` Feature Map. |
| `pdd lint [STORY...] [--diff [BASE]]` | Offline structural, SVG, scenario, and diff lint (0 AI, 0 network). Pass `--remote` for hosted lint. |
| `pdd prove [--base REF]` | Run offline lint, diff checks, repo tests, and merge-base `verify.paths` recipes (or `--test`/`--expect` bug contrast). |
| `pdd test [STORY...]` | Run Story tests on the PDD interpreter (`--files` previews uploads; `--read` reads saved results). |
| `pdd <PROMPT.md\|STORY\|.> [args...]` | Run prompts directly on the Prompt Interpreter (`--page`, `--cli`, `--serve PORT`, `--product`, `--stop`). |
| `pdd update [FILE...] [--branch] [--check]` | Inspect changed code vs owning prompts offline. |
| `pdd upgrade [--main]` | Update global `@promptdriven/pdd` and run `pdd setup --upgrade` (`--main` tracks pinned `main`). |
| `pdd product status\|next\|start` | Track multi-part product plans and prepare scoped `/pdd` run handoffs. |
| `pdd autopilot start\|stop\|status\|tick\|cluster\|eject\|investigate` | Run, schedule, inspect, plan, customize, and investigate headless Autopilot runs. |
| `pdd metrics [--repo OWNER/REPO] [--tz IANA] [--day-start HH:MM] [--window DUR]` | Measure Autopilot PR quality, merge rate, regressions, and run outcomes for any repo and custom time window. |
| `pdd accounts` | Manage enrolled and shared Codex/Claude logins in PDD Cloud and optional shell auto-switch. |
| `pdd help prompting` | Show the quick PDD authoring workflow and local guide paths. |

Run `pdd --help` for the overview, `pdd <command> --help` for full options, or read the [CLI reference](docs/cli.md).

## Key ideas

- **Prompt space and code space:** Your program lives in prompt space first (`prompts/*.prompt.md`, `user_stories/*.md`, `tests/*.json`). Check, run, and approve it there; code follows the approved prompts.
- **Stories:** One cohesive user loop per Story (`<= 35` lines, `1–6` numbered acceptance criteria) with exact checks in its scenario JSON.
- **Small test steps:** Keep each test step focused (one action or a short run; 10-minute server cap per step).
- **Prompt review:** New behavior needs human review in chat or GitHub PR review (or an explicit Autopilot run); agents never invent a person's decision.
- **AI-call budgets:** Ceilings, not charges. Checks default to 12 calls/step (`18..1000`); new Prompt Interpreter sessions start at 400 calls (`--max-calls 1..1000`).
- **Fakes:** The interpreter never touches real databases or external services; prompts declare `<port>.<op>` ports and tests bind deterministic fakes ([Ports and CLI](skills/pdd/references/ports-and-cli.md)).
- **Scoped uploads:** `pdd test` uploads only Git-visible files needed by the selected Stories and refuses secret-like names (`pdd test --files` previews).

## Access

`pdd test`, `pdd lint --remote`, direct `pdd <PROMPT.md|STORY|.>` execution, and the Try tools in `pdd mcp` use the hosted PDD interpreter with your GitHub login (`gh auth status`) once PDD Cloud approves your account. Sign up at [promptdriven.ai/login](https://promptdriven.ai/login) with that GitHub account; access activates within 1 minute of approval. For questions, [ask the team](https://github.com/promptdriven/pdd/issues/new?title=%5Baccess%5D%20Interpreter%20access%20for%20) with your GitHub login.

The `/pdd` skill and all other commands (`pdd setup`, `pdd init`, `pdd status`, `pdd lint`, `pdd prove`, `pdd owner`, `pdd files`, `pdd update`) run 100% locally offline.

## Autopilot on your own repository

Autopilot runs bounded, playbook-driven stages on GitHub issues using a `WORKFLOW.md` configuration and playbooks loaded strictly from your trusted base ref (`origin/<base>`). Bundled playbooks (`src/autopilot/playbooks/`) work out of the box and can be customized locally with `pdd autopilot eject`. For each unblocked issue, Autopilot triages in read-only mode, solves in an isolated Git worktree (`pdd/issue-<N>`), runs deterministic verification (`pdd lint --diff`, repo tests, and `pdd prove`), runs clean-context adversarial break-testing (`BREAK-IT.md`) and blind read-only review (`REVIEW.md`) on the exact committed `HEAD` SHA, opens one pull request, and updates a single `## PDD Autopilot Workpad` comment in place.

In `observe` mode (the default), Autopilot completes verification, break-testing, and review, opens the PR, and holds for a person to merge. In `auto` mode (enabled by committing `mode: auto` to `WORKFLOW.md` on the base branch), Autopilot requires a cross-family blind reviewer and enqueues or merges the PR on the exact verified `HEAD` SHA once CI passes. Edits to `protected_paths` (always including `WORKFLOW.md`, `.pdd/autopilot/**`, `pdd.json`, `package.json`, `.github/workflows/**`, `CODEOWNERS`, and build manifests) and required GitHub branch reviews always hold for a person. A post-merge circuit breaker monitors base CI regressions, reverts, and reopened issues, tripping back to `observe` mode until you investigate and clear it.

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

2. Install and sign in to at least one coding agent (for Codex: `npm install -g @openai/codex && codex login && codex login status`; for Claude Code: `npm install -g @anthropic-ai/claude-code && claude auth login && claude auth status --json`; Antigravity CLI `agy` and Gemini CLI are also supported). For `auto` mode, sign in to two providers from different model families so `REVIEW.md` runs cross-family.
3. Initialize your repository and optionally eject `WORKFLOW.md` (or any individual playbook) to customize settings such as `base`, `label`, `providers`, `trusted_users`, `protected_paths`, or `mode`:

   ```sh
   cd your-repo
   pdd init
   pdd autopilot eject WORKFLOW.md
   ```

   Commit and push `WORKFLOW.md` (and any `.pdd/autopilot/*.md` overrides) to your base branch (`origin/<base>`). An empty `trusted_users: []` trusts the repo owner and write-access collaborators.
4. Plan backlog dependencies and preview or run a bounded tick:

   ```sh
   pdd autopilot cluster
   pdd autopilot tick --issue 12 --dry-run
   pdd autopilot tick --issue 12
   ```

5. Start the runner, inspect state, or investigate post-merge incidents:

   ```sh
   pdd autopilot start --mode observe   # or: pdd autopilot start --mode auto (requires mode: auto in WORKFLOW.md)
   pdd autopilot status --json
   pdd metrics --tz America/Los_Angeles --day-start 09:00 --window 7d
   pdd autopilot investigate
   pdd autopilot stop
   ```

   Issues with the `pdd:autopilot` label (configurable via `label:` in `WORKFLOW.md`) get queue priority, and issues with open GitHub `blocked-by` parents wait until unblocked. When Autopilot needs a human decision, it records the question in its `## PDD Autopilot Workpad` comment and pauses that issue until a trusted person replies. If the post-merge circuit breaker trips, run `pdd autopilot investigate`, resolve the regression, and clear it with `pdd autopilot stop --clear-breaker`.

See the [CLI reference](docs/cli.md#autopilot-on-this-machine) for all options and safeguards.

## Cloud accounts

`pdd accounts` stores enrolled Codex and Claude logins in PDD Cloud with envelope encryption and writes only short-lived stripped passes (`refresh_token: ""`) to local `0600` files so only PDD Cloud refreshes tokens. Inside `pdd` and `pdd autopilot`, steps lease an account automatically, isolate Codex steps in a disposable `0700` overlay folder, rotate when a 5-hour or weekly window reaches 100%, and never spend usage-reset credits. Plain terminal `codex` and `claude` sessions stay untouched unless you opt in with `pdd accounts auto on` (`pdd accounts auto off` removes the wrapper cleanly). See [Cloud accounts](docs/cli.md#cloud-accounts).

## When something goes wrong

| You see | What to do |
|---|---|
| `Your GitHub account does not have PDD interpreter access yet…` (exit 5) | Sign up at [promptdriven.ai/login](https://promptdriven.ai/login) with your `gh` GitHub account. See [Access](#access). |
| `PDD Cloud could not confirm your access. Try again in a minute.` (exit 5) | Wait one minute and retry the command. |
| `Please update pdd: …` | Run `pdd upgrade` (or re-run the install steps). |
| `npm error code EEXIST` on `<prefix>/bin/pdd` | Remove the conflicting unscoped package: `npm uninstall -g pdd && npm install -g @promptdriven/pdd` (never `--force`). |
| `REFUSED` / `no verdict` (exit 3, 4 or 5) | Read the reason under the line and run `pdd lint` first. See [Stories and scenario JSON](skills/pdd/references/stories.md). |
| `FAILED` (exit 1) | Read the failed check and report. A person decides expected values. |
| `UNKNOWN` or `Still running` (exit 3) | Run `pdd test --read` later; do not resend the same check. |
| `STOPPED … took more than 10 minutes` | Split the test step into smaller steps and re-run. |
| `This Try session is busy.` | Wait for the current Prompt Interpreter command to finish. |
| `The runtime is busy` (exit 5) or `Too many Try links are open.` | Wait a few minutes or close unused sessions with `pdd --stop STORY`. |
| `This Try has ended` | Session hit its call limit or 24-hour TTL; run `pdd STORY --new`. |
| `Refusing --mode auto: trusted … sets mode: observe` or active circuit breaker | Commit `mode: auto` to `WORKFLOW.md` on your base branch, or run `pdd autopilot investigate` and `pdd autopilot stop --clear-breaker` after resolving a post-merge regression. |
| `pdd --version` does not print `0.1.56` | Another `pdd` comes first on PATH. Run `"$(npm prefix -g)/bin/pdd" --version` for the exact fix line. |

The [usage guide](docs/USAGE.md#13-troubleshooting) has more.

## Report a problem

Follow [docs/ISSUES.md](docs/ISSUES.md) (your agent can follow it too):

1. Run `pdd --version` (must print `0.1.` and a number).
2. Search [open issues](https://github.com/promptdriven/pdd/issues) and comment if your issue already exists.
3. Otherwise fill the [issue form](https://github.com/promptdriven/pdd/issues/new?template=bug.yml) with one problem, exact command, and output (never paste tokens, Prompt Interpreter links, or private code).

## Links

- [Documentation](docs/index.md): [Usage guide](docs/USAGE.md), [Workflows](docs/workflows.md), [CLI reference](docs/cli.md), and [Prompting guide](skills/pdd/references/prompting.md).
- [`skills/pdd/SKILL.md`](skills/pdd/SKILL.md): the `/pdd` skill and on-demand guides (`skills/pdd/references/`).
- [Release notes](https://github.com/promptdriven/pdd/releases).
- [Contributing](CONTRIBUTING.md).

## License

[MIT](LICENSE).
