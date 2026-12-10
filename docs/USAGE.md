# Usage guide

You talk to your coding agent. Your agent runs PDD. This page shows the full path, from install to pull request, in five steps.

**Have 2 minutes?** Follow steps 1 through 3 to install, sign in, and create your first prompt-backed app.

| Step | You do | You get |
|---|---|---|
| [1. Install](#1-install) | Paste one line into your agent | The `pdd` command and the `/pdd` and `/pdd-autopilot` skills |
| [2. Sign in](#2-sign-in-to-pdd-cloud) | Run `gh auth login` and sign in to PDD Cloud | Live prompt runs and hosted prompt tests |
| [3. Ask](#3-ask-your-agent) | Type `/pdd` and what you want | Prompts, Stories, and tests |
| [4. Run](#4-run-it-before-code-exists) | Run `pdd .` and interact with your app | The right behavior, before code exists |
| [5. Ship](#5-review-and-ship) | Tell the agent to continue | Tested code and one pull request |

<a id="1-before-you-start"></a>
<a id="2-install"></a>

## 1. Install

Do this one time on each machine. Paste this line into **Claude Code**, **Codex**, or **Antigravity** (`agy`):

```text
Install and set up pdd-cli
```

Or run one of these in your terminal:

With npm:

```sh
npm install -g @promptdriven/pdd && pdd setup
```

With uv (Python):

```sh
uv tool install pdd-cli && pdd setup
```

`pdd setup [--yes] [--skip-repo] [--skills-dir PATH]` installs the `/pdd` and `/pdd-autopilot` skills for your coding agents and offers to connect live preview tools. `--yes` confirms only MCP registration. `--skills-dir PATH` selects a custom skill folder.

With stdin and stdout on a terminal inside a Git worktree and `CI` unset or empty, setup lists the instruction files it would create or update and asks `Apply repository setup? [Y/n]`. Press Enter to apply or type `n` to skip. Use `--skip-repo` to omit the offer. For scripts and CI, run `pdd init` explicitly if you want the instructions.

You need Git and one signed-in coding agent: **Claude Code** (`claude` / `pdd claude`), **Codex** (`codex` / `pdd codex`), or **Antigravity** (`agy` / `pdd agy`). The npm install also needs [Node.js](https://nodejs.org) 22 or newer. PDD is tested on macOS and Linux.

Check that everything is healthy:

```sh
pdd doctor
```

> [!IMPORTANT]
> The package is `@promptdriven/pdd` on npm and `pdd-cli` on PyPI. The unscoped npm package `pdd` is a different project. When installing a Git tag or branch directly (for example `github:promptdriven/pdd`), npm 12+ requires `--allow-git=root`.

<a id="2-sign-in-for-live-previews-optional"></a>

## 2. Sign in to PDD Cloud

Sign in so you can run your prompts live on the PDD Prompt Interpreter (`pdd .`) and run hosted prompt tests (`pdd test`):

1. Run `gh auth login` (install the [GitHub CLI](https://cli.github.com) first if needed).
2. Sign in at [promptdriven.ai/login](https://promptdriven.ai/login) with the same GitHub account.

Approved accounts connect within 1 minute.

*(Offline commands such as `pdd lint`, `pdd status`, and `pdd prove` also work locally without signing in.)*

<a id="4-the-pdd-skills"></a>
<a id="5-set-up-a-repo-and-use-the-skills"></a>
<a id="6-work-on-issues-with-pdd-and-autopilot"></a>

## 3. Ask your agent

Start a new chat in any repository (so your agent loads the skill). Type `/pdd`, then say what you want in plain words:

```text
/pdd Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button
```

More examples you can ask for the same way:

```text
/pdd Add a CSV export button to the orders page
/pdd The export button does nothing on Safari
/pdd Fix the typo in the footer
```

In Claude Code and Antigravity, type `/pdd`. In Codex, type `$pdd` instead of `/pdd`. In any agent, you can also ask for the `pdd` skill by name.

The skill picks the right path for your request:

| You ask for | Your agent does this |
|---|---|
| A feature | Writes the prompt, Story, and tests first, then shows them to you. |
| A bug fix | Writes a failing test first, then fixes the prompt and code. |
| A small change to docs or config | Makes the change directly. |
| A whole product | Creates a multi-part plan, then builds one part at a time. |

Your agent asks a question only when a product decision is yours. See the [Prompting guide](PROMPTING.md) for real examples and tips.

<a id="7-check-prompts-on-the-pdd-interpreter"></a>
<a id="7-check-prompts-on-the-pdd-runtime"></a>

<a id="4-try-it-before-code-exists"></a>

## 4. Run it before code exists

Before writing code, your agent stops and shows a short summary of the Story and its test cases, plus a command to run your prompts live:

Open the whole project:

```sh
pdd .
```

Or open one prompt directly:

```sh
pdd prompts/game.prompt.md
```

What opens depends on what your prompt builds:

| Prompt type | What `pdd` opens |
|---|---|
| **UI screen** | A clickable browser preview |
| **CLI tool** | A terminal shell where you can run your real commands |
| **HTTP API** | A local server on `http://127.0.0.1:8080` (`curl` works) |
| **Typed logic** | A browser form to test inputs and outputs |

Click through or run commands against the live session. If something feels wrong, tell your agent in plain words. Your agent updates the prompt, and you run it again — fixing wrong ideas in prompts before any code exists.

Good to know:

- Live runs execute on the **PDD Prompt Interpreter**. Each link expires after 24 hours.
- **Keep run links private.** Anyone with a link can use the session and spend its AI calls.
- `pdd test` checks every Story against your prompts. Your agent runs it for you.
- **Need access?** Sign in at [promptdriven.ai/login](https://promptdriven.ai/login) with your `gh` GitHub account (step 2). Offline checks (`pdd lint`, `pdd prove`) still run locally.

## 5. Review and ship

When the behavior feels right, tell your agent to continue. Your agent then:

1. Builds the code from your prompts.
2. Runs your repo's tests and `pdd prove` to verify the code matches the prompts.
3. Opens one pull request when you ask.

You stay in control:

- **You decide expected results.** The agent never invents a product decision for you.
- **You merge.** PDD has no merge command. The agent merges only when you explicitly ask.
- **You read the proof.** Check the test results and `pdd prove` output before merging.

## What PDD puts in your repository

| File | What it is |
|---|---|
| `prompts/*.prompt.md` | The source of truth. Each prompt says what one module must do. |
| `user_stories/*.md` | Stories. Each Story says what a user does and sees. |
| `tests/*.json` | Concrete test cases that check each Story. |
| Your code | Built from the prompts, with a `// Prompt:` line at the top of each owned file. |

To change behavior later, change the prompt first. Your agent updates both when you ask with `/pdd`.

## Commands you can run yourself

Your agent runs these for you, and you can also run them directly:

| Command | What it does |
|---|---|
| `pdd doctor` | Checks your install and prints the fix for each problem. |
| `pdd status` | Shows prompts, Stories, and tests in this repo (offline). |
| `pdd .` | Opens a live preview of the whole project. |
| `pdd test` | Checks your Stories against your prompts on the interpreter. |
| `pdd prove` | Runs offline lint, repo tests, and real-path checks on your code. |

See the [CLI reference](cli.md) for every command and flag.

<a id="8-customize-project-lint-and-verification-rules"></a>
<a id="many-accounts"></a>

## Optional extras

- **Mark a repo as a PDD repo for teammates:** Run `pdd init` from the Git worktree. It adds or refreshes a four-line Prompt Space first block in `AGENTS.md` and in `CLAUDE.md` when Claude Code is detected or the file exists. It also reports the detected language and test command.
- **Tab completion:** Add `source <(pdd completion zsh)` to `~/.zshrc` (after `compinit`), or `source <(pdd completion bash)` to `~/.bashrc`.
- **Project rules (`pdd.json`):** Customize lint rules and real-path checks. See [Project lint and verification rules](internal/cli-internals.md#project-lint-and-verification-rules).
- **Multiple agent accounts:** Configure named accounts in `~/.config/pdd/agents.json`. See [Many accounts](internal/cli-internals.md#many-accounts).

<a id="23-start-autopilot-on-your-repository"></a>
<a id="clean-up-after-a-run"></a>

## Autopilot

Autopilot works on your GitHub issues without a chat. It opens one verified, reviewed pull request for each issue and waits for you to merge. See the [Autopilot guide](AUTOPILOT.md).

<a id="update-and-uninstall"></a>

## Update and uninstall

Update an npm install and its skill:

```sh
pdd update
```

Update a uv install and its skill:

```sh
uv tool upgrade pdd-cli && pdd setup
```

Start a new agent chat after updating so your agent loads the updated skill.

To uninstall, run `npm uninstall -g @promptdriven/pdd` or `uv tool uninstall pdd-cli`. To also remove skill folders and local state, see [Uninstall](internal/cli-internals.md#uninstall).

<a id="12-known-limits"></a>

## Known limits

- PDD is tested on macOS and Linux.
- Live prompt runs (`pdd .`) and hosted prompt tests (`pdd test`) require PDD Cloud sign-in (`gh auth login` and [promptdriven.ai/login](https://promptdriven.ai/login)). Offline commands (`pdd lint`, `pdd status`, `pdd prove`) work locally.
- Without `--agent NAME`, PDD picks the first ready agent automatically.
- Read the test results and `pdd prove` output before merging a pull request.

<a id="3-if-you-have-the-old-python-pdd"></a>
<a id="13-troubleshooting"></a>
<a id="14-report-a-problem"></a>

## Troubleshooting

Run `pdd doctor` first. Then see [Troubleshooting](TROUBLESHOOTING.md), or follow [Report a problem](ISSUES.md) to file an issue.

## Where to go next

- [Prompting guide](PROMPTING.md) — Real examples of prompts, Stories, and tests, and how to review them.
- [CLI reference](cli.md) — 7-command cheat sheet and every `pdd` command.
- [Autopilot](AUTOPILOT.md) — Let PDD work on your GitHub issues automatically.
- [Build a whole product](build-a-whole-product.md) — Plan and build a product with several parts.
