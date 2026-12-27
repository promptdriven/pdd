# Usage guide

You talk to your coding agent. Your agent runs PDD. This page shows the full path, from install to pull request, in five steps.

For offline authoring and checks, start with steps 1 and 3. To run live previews or hosted tests, complete step 2.

| Step | You do | You get |
|---|---|---|
| [1. Install](#1-install) | Paste one line into your agent | The `pdd` command and the `/pdd` and `/autopilot` skills |
| [2. Sign in](#2-sign-in-for-pdd-cloud) | Authenticate with GitHub and get PDD Cloud access | Live runs and hosted `pdd test` on the Prompt Interpreter |
| [3. Ask](#3-ask-your-agent) | Type `/pdd` and what you want | Prompts, `.prompt.svg` cards, `.ui.svg` mockups, Stories, and tests |
| [4. Run](#4-run-it-before-code-exists) | Run the live preview | The right behavior, before code exists |
| [5. Ship](#5-review-and-ship) | Tell the agent to continue | Tested code, `pdd prove` verification, and one pull request |

<a id="1-before-you-start"></a>
<a id="2-install"></a>

## 1. Install

PDD is tested on macOS and Linux. Use [Node.js](https://nodejs.org) **22.16.0 or later** to install PDD via npm, run hosted Prompt Interpreter commands (`pdd test`, `pdd .`, `pdd lint --remote`, `pdd mcp`), or use Client JIT (`pdd test --jit`).

Do this one time on each machine. Paste this line into **Codex**, **Claude Code**, **Gemini CLI**, or **Antigravity**:

```text
Install and set up pdd-cli
```

Or run one of these in your terminal:

With npm (requires Node.js >= 22.16.0):

```sh
npm install -g @promptdriven/pdd && pdd setup
```

With uv (Python):

```sh
uv tool install pdd-cli && pdd setup
```

### Set up with an AI agent

Run this command to set up PDD and install Codex and Claude Code.

```sh
pdd setup --yes --agent codex,claude
```

Download Antigravity (`agy`) from [Google Antigravity](https://antigravity.google), then run `pdd setup` to configure it for PDD. Run `pdd agy` to launch Antigravity with a PDD Cloud account. Setup also configures the PDD skills for detected Gemini CLI installations.

`pdd setup` checks and installs prerequisites (`git`, Node.js 22.16.0 or later, and `gh`), installs the `/pdd` and `/autopilot` skills, and offers to register the Prompt Interpreter MCP tools and write Prompt Space notes. `--yes` accepts the machine setup prompts. Setup lists any steps that need your participation, such as GitHub sign-in, PDD Cloud access, and account connections. If your agent runs setup, it walks you through those steps one at a time. See the [CLI reference](cli.md#set-up-your-machine-and-repo) for setup options.

With stdin and stdout on a terminal inside a Git worktree and `CI` unset or empty, setup lists the repository files it would create or update (`AGENTS.md`, `CLAUDE.md`, `.gitattributes`) and asks `Apply repository setup? [Y/n]`. Press Enter to apply or type `n` to skip. Use `--skip-repo` to omit the offer. For scripts and CI, run `pdd init` explicitly.

Run the local setup check:

```sh
pdd doctor
```

> [!IMPORTANT]
> The package is `@promptdriven/pdd` on npm and `pdd-cli` on PyPI. The unscoped npm package `pdd` is a different project. When installing a Git tag or branch directly (for example `github:promptdriven/pdd`), npm 12+ requires `--allow-git=root`.

<a id="2-sign-in-for-live-previews-optional"></a>

## 2. Sign in for PDD Cloud

Offline commands (`pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd prove`, `pdd init`, `pdd autopilot`, `pdd help`, and authoring with `/pdd`) work locally with zero network calls and no account; `pdd doctor` runs read-only local checks plus one bounded unauthenticated TLS reachability check to Cloud Accounts.

The **Prompt Interpreter** requires GitHub sign-in and approved PDD Cloud access for live runs (`pdd .`), hosted prompt tests (`pdd test`), `pdd lint --remote`, and `pdd mcp`.

1. Run `gh auth login` (install the [GitHub CLI](https://cli.github.com) first if needed).
2. Apply for PDD Cloud access with `pdd request-access`, and check your approval status with `pdd request-access --status` (or sign in at [promptdriven.ai/login](https://promptdriven.ai/login) with the same GitHub account):

```sh
pdd request-access          # apply for PDD Cloud access
pdd request-access --status # check approval status
```

Approved accounts connect within 1 minute.

<a id="4-the-pdd-skills"></a>
<a id="5-set-up-a-repo-and-use-the-skills"></a>
<a id="6-work-on-issues-with-pdd-and-autopilot"></a>

## 3. Ask your agent

Start a new chat in any repository so your agent loads the skill. Type `/pdd` in **Claude Code**, **Gemini CLI**, or **Antigravity** (`$pdd` in **Codex**), then say what you want in plain words:

```text
/pdd Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button
```

More examples you can ask for the same way:

```text
/pdd Add a CSV export button to the orders page
/pdd The export button does nothing on Safari
/pdd Fix the typo in the footer
```

The skill picks the right mode for your request:

| You ask for | Your agent does this |
|---|---|
| A feature | Authors the prompt, `.prompt.svg` card, `.ui.svg` mockup (for UI), Story, and tests first, then shows them to you. |
| A bug fix | Reproduces with a failing-first test, then fixes the owning prompt and code. |
| A small change to docs or config | Makes the change directly (`0` owned/product files touched). |
| A whole product | Plans `product/map.md`, `product/plan.md`, `product/architecture.md`, and `contracts/`, then builds one part at a time. |

Your agent asks a question only when a product decision is yours. See the [Prompting guide](PROMPTING.md) for real examples and tips.

<a id="7-check-prompts-on-the-pdd-interpreter"></a>
<a id="7-check-prompts-on-the-pdd-runtime"></a>

## 4. Run it before code exists

Before writing code, your agent runs `pdd draw`, `pdd lint`, and `pdd test`, then pauses with a short summary of the Story and its test cases plus a command to open a live preview on the **Prompt Interpreter**.

Run the whole project:

```sh
pdd .
```

Or run one prompt or Story directly:

```sh
pdd prompts/game.prompt.md
```

What opens depends on what your prompt builds:

| Prompt type | What `pdd .` opens |
|---|---|
| **UI screen** | A clickable browser preview rendered from prose and `views/*.ui.svg` |
| **CLI tool** | A terminal shell where you can run your real commands |
| **HTTP API** | A local server on `http://127.0.0.1:8080` (`curl` works) |
| **Typed logic** | A browser form (or direct CLI invocation) to run inputs and inspect outputs |

Click through or invoke the preview. If something feels wrong, tell your agent in plain words. Your agent updates the prompt, refreshes `.prompt.svg` with `pdd draw`, and runs again — fixing wrong ideas in prompts before any code exists.

Good to know:

- Live previews run on the **Prompt Interpreter**. Each session link expires after 24 hours.
- **Keep preview links private.** Anyone with a link can use the session and spend its AI calls.
- `pdd test` checks every Story against your prompts (with `Node.js >= 22.16.0`, `pdd test --jit` runs validated compiled operations locally and falls back to the interpreter for the rest).
- **No account yet?** You still get the plain-English summary, `.prompt.svg` cards, `.ui.svg` mockups, and all offline `pdd lint` checks.

## 5. Review and ship

When the behavior feels right, tell your agent to continue. Your agent then:

1. Builds the code from your prompts and keeps `// Prompt:` ownership headers current.
2. Runs native tests and `pdd prove` to verify the code matches the prompts on the real user path.
3. Opens one pull request when you ask.

You stay in control:

- **You decide expected results.** The agent never invents a product decision for you.
- **You merge.** PDD has no merge command. The agent merges only when you explicitly ask.
- **You read the proof.** Check the test results and `pdd prove` output before merging.

## What PDD puts in your repository

| File | What it is |
|---|---|
| `prompts/*.prompt.md` | The source of truth. Each prompt states what one module must do and why. |
| `.pdd/cards/**/*.prompt.svg` | Deterministic visual cards rendered offline by `pdd draw` from each prompt's I/O table. |
| `prompts/.../views/*.ui.svg` | Realistic SVG mockups for UI screen prompts. |
| `user_stories/*.md` | Stories. Each Story states one cohesive user loop and 1–6 observable criteria. |
| `tests/*.json` | Concrete test scenarios that check each Story. |
| Your code | Built from the prompts, with a `// Prompt:` line in the first 4 KiB of each owned file. |

To change behavior later, update the prompt first. Your agent updates prompts, cards, tests, and code together when you ask with `/pdd`.

## Commands you can run yourself

Your agent runs these for you, and you can also run them directly:

### Offline commands

Zero network, zero AI, native compiled Rust:

| Command | What it does |
|---|---|
| `pdd lint` | Runs fast offline structural, SVG, and scenario checks (`--ai` adds advisory AI review). |
| `pdd draw` | Renders `<stem>.prompt.svg` cards offline (`--check` verifies freshness). |
| `pdd status` | Shows prompts, Stories, tests, ownership, and `verify.checks` offline. |
| `pdd owner` | Shows which prompt owns each code file from its top-of-file owner line. |
| `pdd prove` | Runs offline diff lint, matched real-path checks, and repository tests using merge-base configuration by default. Use `--trust-worktree` for local configuration. |
| `pdd init` | Adds the four-line Prompt Space block to `AGENTS.md`/`CLAUDE.md` and `.prompt.svg` rules to `.gitattributes`. |
| `pdd autopilot` | Prints a quick offline Autopilot setup and runner guide. |
| `pdd help` | Shows CLI help (`pdd help all` lists every command). |

### Cloud & network commands

| Command | What it does |
|---|---|
| `pdd doctor` | Runs read-only checks on Node.js >= 22.16.0, installs, skills, MCP configs, local `gh` sign-in, hosts-file overrides, and bounded strict-TLS Cloud Accounts reachability. |
| `pdd setup` | Checks prerequisites and PDD Cloud access, installs skills, pre-stages `@promptdriven/runtime-client`, and registers MCP tools. |
| `pdd update` | Updates `pdd` through npm, Volta, uv tool, or pipx and refreshes skills. |
| `pdd request-access` | Applies for PDD Cloud access (`--status` checks approval status). |
| `pdd .` | Opens a live preview of the project on the Prompt Interpreter. |
| `pdd test` | Checks Stories against prompts on the Prompt Interpreter. |
| `pdd lint --remote` | Runs hosted cross-prompt lint diagnostics on the Prompt Interpreter. |
| `pdd mcp` | Serves the repository's Prompt Interpreter run tools over stdio MCP. |
| `pdd accounts` | Manages PDD Cloud account pools (`pdd codex`, `pdd claude`, and `pdd agy` launch wrapped sessions). |
| `pdd install herdr` | Installs Herdr Mission-Control for Autopilot. |
| `pdd metrics` | Measures GitHub issue pool, PR throughput, merge conversion, and regressions. |

See the [CLI reference](cli.md) for every command and flag.

<a id="8-customize-project-lint-and-verification-rules"></a>
<a id="many-accounts"></a>

## Optional extras

- **Mark a repo as a PDD repo for teammates:** Run `pdd init` from the Git worktree. It adds or refreshes the four-line Prompt Space first block in `AGENTS.md` (and `CLAUDE.md` when Claude Code is detected or exists), marks `.pdd/cards/**` and `*.prompt.svg` as generated in `.gitattributes`, and reports the detected language and test command.
- **Cloud account pools (`pdd accounts`):** Enroll, share, and lease Codex, Claude, and Antigravity seats via PDD Cloud while keeping personal logins untouched. Launch wrapped sessions directly with `pdd codex`, `pdd claude`, and `pdd agy` (also `pdd-codex`, `pdd-claude`, `pdd-agy`). See [Cloud accounts](cli-internals.md#cloud-accounts).
- **Tab completion:** Add `source <(pdd completion zsh)` to `~/.zshrc` (after `compinit`), or `source <(pdd completion bash)` to `~/.bashrc`.
- **Project rules (`pdd.json`):** Customize lint rules and real-path verification recipes. See [Project lint and verification rules](cli-internals.md#project-lint-and-verification-rules).
- **Multiple agent launchers:** Configure named launchers in `~/.config/pdd/agents.json`. See [Many accounts](cli-internals.md#many-accounts).

<a id="23-start-autopilot-on-your-repository"></a>
<a id="clean-up-after-a-run"></a>

## Autopilot

Autopilot runs as the `/autopilot` skill (`$autopilot` in Codex) inside your coding agent. It uses native subagents by default and automatically selects Herdr Mission-Control when the caller is attached to a live Herdr session. Use `--no-herdr` or `runner: subagents` to select native subagents. It opens one verified, reviewed pull request per issue in an isolated Git worktree, enforces three offline safety gates (`pdd autopilot check-policy`, `verify-receipt`, `ship-check`), and waits for you to merge by default (`observe` mode). Run `pdd autopilot` for a quick offline guide and `pdd metrics` for your PR scorecard. See the [Autopilot guide](AUTOPILOT.md).

<a id="update-and-uninstall"></a>

## Update and uninstall

Update an npm, Volta, uv tool, or pipx install and refresh skills:

```sh
pdd update
```

Start a new agent chat after updating so your agent loads the refreshed `/pdd` and `/autopilot` skills.

To remove PDD skills, MCP registrations, managed runtime-client cache, and PDD state cleanly without touching personal `~/.claude` or `~/.codex` data:

```sh
pdd uninstall
```

Then uninstall the package (`npm uninstall -g @promptdriven/pdd` or `uv tool uninstall pdd-cli`). Pass `--dry-run` first to preview every path `pdd uninstall` would touch. See [Uninstall](cli-internals.md#uninstall).

<a id="12-known-limits"></a>

## Known limits

- The offline commands and all Cloud & network commands except the hosted Prompt Interpreter commands run without Node.js. See [Install](#1-install) for commands that require Node.js.
- Without `--provider NAME`, `pdd lint --ai` picks the first ready agent automatically.
- Read the test results and `pdd prove` output before merging a pull request.

<a id="3-if-you-have-the-old-python-pdd"></a>
<a id="13-troubleshooting"></a>
<a id="14-report-a-problem"></a>

## Troubleshooting

Run `pdd doctor` first. Then see [Troubleshooting](TROUBLESHOOTING.md) (including [Two pdd commands on one machine](TROUBLESHOOTING.md#two-pdd-commands-on-one-machine) if an older Python `0.0.x` install is on your `PATH`), or follow [File an issue](ISSUES.md) to open a bug report or feature request.

## Where to go next

- [Prompting guide](PROMPTING.md) — Plain-English prompts, `.prompt.svg` cards, Stories, and reviews.
- [CLI reference](cli.md) — Everyday cheat sheet and every `pdd` command.
- [Autopilot](AUTOPILOT.md) — Work through GitHub issues with `/autopilot`, optional `pdd install herdr`, and `pdd metrics`.
- [Build a whole product](build-a-whole-product.md) — Plan and build a product with several parts.

### Try approved local code

For a local CLI, declare a target in `pdd.json`. Tag its source with the owning prompt and include build scripts, lockfiles and other dependencies in `inputs`.

```json
{
  "entry": "prompts/game.prompt.md",
  "code": {
    "targets": {
      "prompts/game.prompt.md": {
        "kind": "cli",
        "build": ["rustc", "game.rs", "-o", "game"],
        "start": ["./game"],
        "inputs": [],
        "env": []
      }
    }
  }
}
```

Review the commands and source before running `pdd test --approve-workspace`. Approval covers this checkout and its current configuration. A passing local Story run saves a receipt outside Git. Try starts the program in a scratch directory. It only forwards ambient variables named in the target's `env` array. Trusted programs still have your operating system's file permissions.

Run `pdd . --cli --shell` to use the terminal. After a code edit, `pdd . --dev` permits an explicitly unverified run. A simultaneous prompt edit blocks execution. Local Story checks print `local code` and never prove a prompt. Use `--no-jit` or `--interpreter-only` for the Interpreter. Stale code fails `pdd test --ci`, including when `CI=true` or `CI=1` enables that policy automatically.
