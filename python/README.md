<p align="center">
  <a href="https://promptdriven.ai"><img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-light.png" alt="Prompt Driven: The Last Programming Language" width="890"></a>
</p>

<p align="center">
  <strong>Free PDD Accounts: get more from the AI coding plans you already pay for.</strong><br>
  <strong>Prompt Space: run and verify your prompts before code exists.</strong>
</p>

<p align="center">
  <a href="https://pypi.org/project/pdd-cli/"><img src="https://img.shields.io/pypi/v/pdd-cli?style=flat-square&label=pypi&labelColor=0A0A23&color=0891B2" alt="PyPI version"></a>
  <a href="https://www.npmjs.com/package/@promptdriven/pdd"><img src="https://img.shields.io/npm/v/%40promptdriven%2Fpdd?style=flat-square&label=npm&labelColor=0A0A23&color=0891B2" alt="npm version"></a>
  <a href="https://github.com/promptdriven/pdd/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/promptdriven/pdd/ci.yml?branch=main&style=flat-square&label=ci&labelColor=0A0A23&color=0891B2" alt="CI status"></a>
  <a href="https://github.com/promptdriven/pdd/blob/main/LICENSE"><img src="https://img.shields.io/github/license/promptdriven/pdd?style=flat-square&label=license&labelColor=0A0A23&color=0891B2" alt="MIT license"></a>
  <a href="https://discord.gg/Yp4RTh8bG7"><img src="https://img.shields.io/badge/discord-join-5865F2?style=flat-square&logo=discord&logoColor=white&labelColor=0A0A23" alt="Discord"></a>
</p>

`pdd-cli` installs PDD, a command-line tool and a set of skills for the coding agent you already use.

| | Free PDD Accounts | Prompt Space |
| --- | --- | --- |
| **The problem** | Your agent hits a 5-hour or weekly quota in the middle of a task. | Your agent builds the wrong thing, and you throw the code away. |
| **What PDD does** | Pools your Codex, Claude Code, and Antigravity seats and rotates when one reaches 100%. | Runs and tests your plain-English prompts, so you fix wrong assumptions before any code is written. |
| **Start with** | `pdd codex`, `pdd claude`, or `pdd agy` | `/pdd` in your agent (`$pdd` in Codex) |

Use either one alone. Together, Prompt Space catches mistakes before your agent spends quota on code, and PDD Accounts switches seats when a quota runs out.

## Install

Pick one:

```sh
# uv
uv tool install pdd-cli && pdd setup
# pip
pip install pdd-cli && pdd setup
# npm
npm i -g @promptdriven/pdd && pdd setup
```

Or paste this into your coding agent:

```text
Install and set up pdd-cli
```

- The wheels contain a prebuilt native Rust binary for macOS, Linux (x64 and arm64), and Windows (x64).
- Node.js >= 22.16.0 is required for the npm package, the Prompt Interpreter, and Client JIT. See [Runtime requirements](#runtime-requirements).
- The npm package is `@promptdriven/pdd`. The unscoped `pdd` package on npm is unrelated.
- For unattended setup, run `pdd setup --yes --agent codex,claude`. It does not sign in for you.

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

These commands run from the native Rust binary and connect to PDD Cloud. PDD does not need Node.js for them.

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

**2. Check the prompts, then run them.** There is no implementation code yet. The second line needs Node.js.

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
  <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png" alt="The PDD steps, from Prompt Space to Code Space" width="890">
</p>

- **Write.** Your agent writes `.prompt.md` specs in plain English, `.ui.svg` screen mockups, and Stories that describe the expected behavior.
- **Review.** `pdd draw` turns each prompt into a deterministic `.prompt.svg` card. `pdd lint` finds structure and spec problems with zero AI calls.
- **Run.** `pdd test` checks your Stories on the Prompt Interpreter. `pdd .` opens a live preview you can use. For a single prompt, use `pdd prompts/app.prompt.md`.
- **Build.** In Code Space, a `// Prompt:` header in each generated file names the prompt that owns it. `pdd prove` verifies the change against your base branch and repository tests.

In Prompt Space, a wrong assumption costs a prompt edit. After code generation, it can cost the whole round.

<p align="center">
  <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-why-light.gif" alt="Model comparing prompt mistakes fixed in Prompt Space with mistakes fixed after code generation" width="890">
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

## Autopilot

Type `/autopilot` in your coding agent, or `$autopilot` in Codex. It turns open GitHub issues into verified, reviewed pull requests in isolated Git worktrees. Autopilot uses native subagents by default and upgrades automatically when `herdr` is installed (`pdd install herdr`).

Measure PR throughput, merge rate, and regressions with `pdd metrics --window 24h`. Add `--offline` to read only the local ledger. The [Autopilot guide](https://github.com/promptdriven/pdd/blob/main/docs/AUTOPILOT.md) covers setup and daily use.

## Runtime requirements

**Native Rust: no Node.js required.** These commands run from the compiled binary in the wheel:

- Offline: `pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd doctor`, `pdd prove`, `pdd init`, `pdd autopilot`, `pdd help`
- GitHub API or local ledger: `pdd metrics` (`--offline` reads only the local ledger)
- Setup, PDD Cloud, and Accounts: `pdd setup`, `pdd update`, `pdd request-access`, `pdd accounts`, `pdd codex`, `pdd claude`, `pdd agy`

**Prompt Interpreter and Client JIT: Node.js >= 22.16.0 required.**

- Prompt Interpreter: `pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd lint --remote`, `pdd mcp`
- Client JIT: `pdd jit status`, `pdd jit compile`, `pdd jit invalidate`, `pdd test --jit`

`pdd setup` pre-stages `@promptdriven/runtime-client` for these commands. Client JIT also needs the local host from the npm package (`runtime-jit/`). You can instead set `PDD_JIT_BRIDGE_PATH` to the path of its `runtime-jit/bridge.mjs`.

## Docs

If something goes wrong, run `pdd doctor` first. Then see [Troubleshooting](https://github.com/promptdriven/pdd/blob/main/docs/TROUBLESHOOTING.md), ask on [Discord](https://discord.gg/Yp4RTh8bG7), or [open an issue](https://github.com/promptdriven/pdd/issues).

- [Usage guide](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md): the full workflow
- [Prompting guide](https://github.com/promptdriven/pdd/blob/main/docs/PROMPTING.md): how to write prompts
- [CLI reference](https://github.com/promptdriven/pdd/blob/main/docs/cli.md): commands and flags
- [Autopilot](https://github.com/promptdriven/pdd/blob/main/docs/AUTOPILOT.md): from GitHub issues to reviewed pull requests
- [Contributing](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md): how to help build PDD

[Website](https://promptdriven.ai) · [Sign in](https://promptdriven.ai/login) · [Releases](https://github.com/promptdriven/pdd/releases) · [MIT license](https://github.com/promptdriven/pdd/blob/main/LICENSE)

<sub>Need the legacy Python <code>0.0.x</code> CLI? Pin it with <code>pip install "pdd-cli&lt;0.1"</code>.</sub>
