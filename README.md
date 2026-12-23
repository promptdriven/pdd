<p align="center">
  <a href="https://promptdriven.ai">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-dark.png">
      <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-light.png">
      <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-light.png" alt="Prompt Driven: The Last Programming Language" width="890">
    </picture>
  </a>
</p>

<p align="center">
  <strong>Free PDD Accounts: get more from the AI coding plans you already pay for.</strong><br>
  <strong>Prompt Space: run and verify your prompts before code exists.</strong>
</p>

<p align="center">
  <a href="https://www.npmjs.com/package/@promptdriven/pdd"><img src="https://img.shields.io/npm/v/%40promptdriven%2Fpdd?style=flat-square&label=npm&labelColor=0A0A23&color=0891B2" alt="npm version"></a>
  <a href="https://pypi.org/project/pdd-cli/"><img src="https://img.shields.io/pypi/v/pdd-cli?style=flat-square&label=pypi&labelColor=0A0A23&color=0891B2" alt="PyPI version"></a>
  <a href="https://github.com/promptdriven/pdd/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/promptdriven/pdd/ci.yml?branch=main&style=flat-square&label=ci&labelColor=0A0A23&color=0891B2" alt="CI status"></a>
  <a href="https://github.com/promptdriven/pdd/blob/main/LICENSE"><img src="https://img.shields.io/github/license/promptdriven/pdd?style=flat-square&label=license&labelColor=0A0A23&color=0891B2" alt="MIT license"></a>
  <a href="https://discord.gg/Yp4RTh8bG7"><img src="https://img.shields.io/badge/discord-join-5865F2?style=flat-square&logo=discord&logoColor=white&labelColor=0A0A23" alt="Discord"></a>
</p>

<p align="center">
  <a href="#install">Install</a> ·
  <a href="#free-pdd-accounts">PDD Accounts</a> ·
  <a href="#prompt-space">Prompt Space</a> ·
  <a href="#commands">Commands</a> ·
  <a href="#docs">Docs</a>
</p>

PDD is a command-line tool and a set of skills for the coding agent you already use.

| | Free PDD Accounts | Prompt Space |
| --- | --- | --- |
| **The problem** | Your agent hits a 5-hour or weekly quota in the middle of a task. | Your agent builds the wrong thing, and you throw the code away. |
| **What PDD does** | Pools your Codex, Claude Code, and Antigravity seats and rotates when one reaches 100%. | Runs and tests your plain-English prompts, so you fix wrong assumptions before any code is written. |
| **Start with** | `pdd codex`, `pdd claude`, or `pdd agy` | `/pdd` in your agent (`$pdd` in Codex) |

Use either one alone. Together, Prompt Space catches mistakes before your agent spends quota on code, and PDD Accounts switches seats when a quota runs out.

<a id="install"></a>

## Install

Pick one:

```sh
# npm
npm i -g @promptdriven/pdd && pdd setup
# uv
uv tool install pdd-cli && pdd setup
# pip
pip install pdd-cli && pdd setup
```

Or paste this into your coding agent:

```text
Install and set up pdd-cli
```

- The npm package is `@promptdriven/pdd`. The unscoped `pdd` package on npm is unrelated.
- The Python wheels contain a prebuilt native Rust binary for macOS, Linux (x64 and arm64), and Windows (x64).
- Node.js >= 22.16.0 is required for the npm package, the Prompt Interpreter, and Client JIT.
- For unattended setup, run `pdd setup --yes --agent codex,claude`. It does not sign in for you.

<a id="access"></a>

### Sign in for cloud features

**No account needed.** These commands make zero network calls: `pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd doctor`, `pdd init`, `pdd prove`, and `pdd autopilot`.

**Free PDD Cloud access.** PDD Accounts and the Prompt Interpreter need a GitHub sign-in:

```sh
gh auth login
pdd request-access
pdd request-access --status
```

You can also sign in at [promptdriven.ai/login](https://promptdriven.ai/login).

## Free PDD Accounts

```sh
# 1. Enroll a seat (codex, claude, or agy)
pdd accounts add --provider codex

# 2. See your 5-hour and weekly quotas
# add --verify for a live quota and sign-in check
pdd accounts

# 3. Launch your agent with automatic seat rotation
pdd codex
```

For the other agents, use `pdd claude` or `pdd agy` in step 3. To import a seat instead of adding one, run `pdd accounts import --provider codex`.

Rotation needs a second seat. Enroll another one, or accept a shared seat with `pdd accounts accept INVITE`.

**Your personal logins stay as they are.** Each leased seat runs in its own managed home. PDD never overwrites `~/.codex/auth.json`, `~/.claude`, or your Antigravity settings.

| To do this | Run this |
| --- | --- |
| Share a seat with a teammate, without exposing the raw credentials | `pdd accounts share LABEL --with USER` |
| Share a seat with a GitHub team | `pdd accounts share LABEL --with ORG/TEAM` |
| See how seats rank for rotation, and why | `pdd accounts why` |
| Preview available usage-limit reset credits | `pdd accounts reset LABEL --dry-run` |
| Set when PDD may use saved Codex resets | `pdd accounts policy LABEL --reset-credits expiring` |

The reset policy is `manual` by default. PDD does not use a saved reset automatically until the seat owner chooses `expiring` or `auto`.

## Prompt Space

**1. Ask your coding agent, in any repository.** This works in Claude Code, Codex, Gemini CLI, and Antigravity. In Codex, type `$pdd` instead of `/pdd`.

```text
/pdd Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button
```

**2. Check the prompts, then run them.** There is no implementation code yet.

```sh
pdd draw && pdd lint
pdd test && pdd .
```

**3. Go to Code Space when the behavior is right.** Your agent generates the code. Verify it before you open a PR:

```sh
pdd prove
```

### How it works

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-dark.png">
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png">
    <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png" alt="The PDD steps, from Prompt Space to Code Space" width="890">
  </picture>
</p>

- **Write.** Your agent writes `.prompt.md` specs in plain English, `.ui.svg` screen mockups, and Stories that describe the expected behavior.
- **Review.** `pdd draw` turns each prompt into a deterministic `.prompt.svg` card. `pdd lint` finds structure and spec problems with zero AI calls.
- **Run.** `pdd test` checks your Stories on the Prompt Interpreter. `pdd .` opens a live preview you can use. For a single prompt, use `pdd prompts/app.prompt.md`.
- **Build.** In Code Space, a `// Prompt:` header in each generated file names the prompt that owns it. `pdd prove` verifies the change against your base branch and repository tests.

In Prompt Space, a wrong assumption costs a prompt edit. After code generation, it can cost the whole round.

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-why-dark.gif">
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-why-light.gif">
    <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-why-light.gif" alt="Model comparing prompt mistakes fixed in Prompt Space with mistakes fixed after code generation" width="890">
  </picture>
  <br>
  <sub>Model of one task with five prompt mistakes. Not a benchmark — your numbers will differ.</sub>
</p>

## Commands

| Capability | Command | What it does | Runs where |
| --- | --- | --- | --- |
| Seat rotation | `pdd codex`, `pdd claude`, `pdd agy` | Launches your agent and rotates seats when a quota reaches 100% | Native Rust + PDD Cloud |
| Quotas and ranking | `pdd accounts`, `pdd accounts why` | Shows 5-hour and weekly quotas, and how seats rank for rotation | Native Rust + PDD Cloud |
| Seat sharing | `pdd accounts share`, `pdd accounts unshare` | Shares a seat with people or teams, or stops sharing it | Native Rust + PDD Cloud |
| Prompt authoring | `/pdd` (`$pdd` in Codex) | Writes prompts, mockups, and Stories with you | Your coding agent |
| Visual cards | `pdd draw` | Draws a `.prompt.svg` card for each prompt | Native Rust, offline |
| Lint | `pdd lint`, `pdd lint --diff` | Finds structure and spec problems with zero AI calls | Native Rust, offline |
| AI lint | `pdd lint --ai` | Adds an advisory AI review | Uses AI calls |
| Story tests | `pdd test` | Tests Stories against your prompts, before code | Prompt Interpreter |
| Live preview | `pdd .` | Runs your prompts as an app you can use | Prompt Interpreter |
| Code verification | `pdd prove` | Verifies code against your base branch and repository tests | Native Rust, offline |
| Autopilot | `/autopilot` (`$autopilot` in Codex) | Turns open GitHub issues into verified, reviewed pull requests | Your coding agent |
| Autopilot metrics | `pdd metrics` | Measures PR throughput, merge rate, and regressions | Native Rust + GitHub API or local ledger |

The agent launchers are also installed as `pdd-codex`, `pdd-claude`, and `pdd-agy`. See the [CLI reference](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) for every command and flag.

<a id="autopilot-on-your-own-repository"></a>

## Autopilot on your own repository

Autopilot turns open GitHub issues into verified, reviewed pull requests. Each task gets its own isolated Git worktree. In your coding agent, type:

```text
/autopilot
```

In Codex, type `$autopilot`. Autopilot uses native subagents by default and upgrades automatically when `herdr` is installed (`pdd install herdr`).

Measure PR throughput, merge rate, and regressions:

```sh
pdd metrics --window 24h
```

Add `--offline` to read only the local ledger. The [Autopilot guide](https://github.com/promptdriven/pdd/blob/main/docs/AUTOPILOT.md) covers setup and daily use.

<a id="when-something-goes-wrong"></a>

## When something goes wrong

Start with the built-in check:

```sh
pdd doctor
```

Then see [Troubleshooting](https://github.com/promptdriven/pdd/blob/main/docs/TROUBLESHOOTING.md), ask on [Discord](https://discord.gg/Yp4RTh8bG7), or [open an issue](https://github.com/promptdriven/pdd/issues).

## Docs

- [Usage guide](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md): the full workflow
- [Prompting guide](https://github.com/promptdriven/pdd/blob/main/docs/PROMPTING.md): how to write prompts
- [CLI reference](https://github.com/promptdriven/pdd/blob/main/docs/cli.md): commands and flags
- [Autopilot](https://github.com/promptdriven/pdd/blob/main/docs/AUTOPILOT.md): from GitHub issues to reviewed pull requests
- [Troubleshooting](https://github.com/promptdriven/pdd/blob/main/docs/TROUBLESHOOTING.md): common problems and fixes
- [Contributing](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md): how to help build PDD

[Website](https://promptdriven.ai) · [Sign in](https://promptdriven.ai/login) · [Releases](https://github.com/promptdriven/pdd/releases) · [Issues](https://github.com/promptdriven/pdd/issues) · [Discord](https://discord.gg/Yp4RTh8bG7) · [MIT license](https://github.com/promptdriven/pdd/blob/main/LICENSE)

## Contributors

<a href="https://github.com/promptdriven/pdd/graphs/contributors">
  <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-contributors.png" alt="PDD contributors">
</a>
