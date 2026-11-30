# pdd-cli

**Write plain-Markdown prompts as source. Test and run them like real apps before coding. Prove every change with your coding agent.**

[![PyPI](https://img.shields.io/pypi/v/pdd-cli?color=blue&label=PyPI)](https://pypi.org/project/pdd-cli/)
[![Python](https://img.shields.io/pypi/pyversions/pdd-cli)](https://pypi.org/project/pdd-cli/)
[![License: MIT](https://img.shields.io/pypi/l/pdd-cli)](https://github.com/promptdriven/pdd/blob/main/LICENSE)

[**Website**](https://promptdriven.ai) | [**Docs**](https://github.com/promptdriven/pdd/tree/main/docs) | [**CLI Reference**](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) | [**GitHub**](https://github.com/promptdriven/pdd) | [**Releases**](https://github.com/promptdriven/pdd/releases)

**`pdd-cli`** is the Python package for [**Prompt Driven Development (PDD)**](https://promptdriven.ai) (also published on npm as [`@promptdriven/pdd`](https://www.npmjs.com/package/@promptdriven/pdd)).

## Why PDD?

Coding agents move fast, but they often guess requirements and write code before anyone agrees on behavior. With PDD, plain-Markdown prompts and user Stories are your source of truth:

```text
Write Prompt & Story -> Lint & Test -> Run Prompt Live -> Approve -> Build & Prove
```

1. **Prompts are your source code:** Describe module rules and user Stories in plain English before generating code.
2. **Test before writing code:** Catch missing requirements and edge cases in Markdown with offline `pdd lint` and hosted `pdd test`.
3. **Run prompts like real apps:** Launch live UIs, CLIs, and HTTP APIs directly from a prompt (`pdd prompts/app.prompt.md`) to try the behavior early.
4. **Prove every real user path:** Run `pdd prove` to verify lint, native tests, and end-to-end checks before opening a PR — or automate issue-to-PR delivery with `pdd autopilot`.
5. **Works with the agents you already use:** Run `pdd setup` once to connect **Claude Code**, **Codex**, **Gemini CLI**, and **Antigravity**.

## 1. Install

```sh
pip install pdd-cli
```

> **Note:** Install `pdd-cli`, not `pdd` (which is an unrelated package on PyPI).

You can also install with `uv tool install pdd-cli`, `pipx install pdd-cli`, or `npm install -g @promptdriven/pdd`.

**Requirements:**

- [Node.js](https://nodejs.org) `>=22.16.0` (`>=22.20.0` for `pdd autopilot`) and [Git](https://git-scm.com). Tested on macOS and Linux.
- Local commands (`pdd setup`, `pdd init`, `pdd status`, `pdd lint`, `pdd prove`, `pdd doctor`) and the `/pdd` skill run 100% offline.
- Hosted Prompt Interpreter commands (`pdd test`, `pdd lint --remote`, direct `pdd <PROMPT.md|STORY|.>`) use your GitHub login (`gh auth login` via [GitHub CLI](https://cli.github.com)) after signing up at [promptdriven.ai/login](https://promptdriven.ai/login).

## 2. Quick Start

```sh
pdd setup          # Install the /pdd skill globally and connect agent MCP tools
cd your-repo
pdd init           # Connect your repository to PDD
```

Open **Claude Code** (`/pdd`), **Codex** (`$pdd`), **Gemini CLI**, or **Antigravity** in your repository and ask for a feature, bug fix, product plan, or small change:

```text
/pdd Add a CSV export button to the orders page.
```

Try your prompts directly before your agent writes code:

```sh
pdd lint                         # Fast offline check (0 AI calls)
pdd test                         # Run Story tests on the PDD interpreter
pdd prompts/app.prompt.md        # Run a prompt as a live UI, CLI, or API
pdd prove                        # Verify lint, repo tests, and real user paths
```

## 3. Core Commands

| Command | What it does |
| --- | --- |
| `pdd setup` | Install the `/pdd` skill globally and connect agent MCP tools |
| `pdd init` | Connect the current repository to PDD and detect its test runner |
| `pdd status` | View prompts, Stories, ownership, and coverage offline |
| `pdd lint` | Check prompts, Stories, SVGs, and diffs offline (0 AI calls) |
| `pdd test` | Run Story scenario tests on the PDD interpreter |
| `pdd <PROMPT.md\|STORY\|.>` | Run prompts directly as live UIs (`--page`), CLIs (`--cli`), or HTTP APIs (`--serve PORT`) |
| `pdd prove` | Verify lint, repo tests, and real user paths before shipping |
| `pdd autopilot` | Run verified, headless issue-to-PR workflows on GitHub issues |
| `pdd doctor` | Check Node, PATH, installed skills, MCP configs, and GitHub sign-in |

Run `pdd --help` for the overview or read the [CLI Reference](https://github.com/promptdriven/pdd/blob/main/docs/cli.md).

## 4. Upgrade

Upgrade `pdd-cli` with your Python package manager, then refresh installed skills and MCP entries with `pdd setup`:

```sh
pip install -U pdd-cli && pdd setup
# or: uv tool upgrade pdd-cli && pdd setup
# or: pipx upgrade pdd-cli && pdd setup
```

> **Note:** `pdd upgrade` updates global npm installs only and does not modify PyPI installations.

## Links

[promptdriven.ai](https://promptdriven.ai) · [Sign Up](https://promptdriven.ai/login) · [Documentation](https://github.com/promptdriven/pdd/tree/main/docs) · [Usage Guide](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md) · [CLI Reference](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) · [npm Package](https://www.npmjs.com/package/@promptdriven/pdd) · [Issues](https://github.com/promptdriven/pdd/issues) · [MIT License](https://github.com/promptdriven/pdd/blob/main/LICENSE)
