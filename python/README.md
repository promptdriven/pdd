<p align="center">
  <a href="https://promptdriven.ai">
    <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-light.png" alt="Prompt Driven: The Last Programming Language" width="890">
  </a>
</p>

<p align="center">
  <strong>Try your features before code exists.</strong><br>
  <code>pdd-cli</code> installs PDD: Prompt-Driven Development for your coding agent.<br>
  Works with Claude Code, Codex, and Antigravity.
</p>

<p align="center">
  <a href="https://pypi.org/project/pdd-cli/"><img src="https://img.shields.io/pypi/v/pdd-cli?style=flat-square&label=pypi&labelColor=0A0A23&color=0891B2" alt="PyPI version"></a>
  <a href="https://www.npmjs.com/package/@promptdriven/pdd"><img src="https://img.shields.io/npm/v/%40promptdriven%2Fpdd?style=flat-square&label=npm&labelColor=0A0A23&color=0891B2" alt="npm version"></a>
  <a href="https://github.com/promptdriven/pdd/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/promptdriven/pdd/ci.yml?branch=main&style=flat-square&label=ci&labelColor=0A0A23" alt="CI status"></a>
  <a href="https://github.com/promptdriven/pdd/blob/main/LICENSE"><img src="https://img.shields.io/github/license/promptdriven/pdd?style=flat-square&label=license&labelColor=0A0A23&color=0891B2" alt="MIT license"></a>
  <a href="https://discord.gg/Yp4RTh8bG7"><img src="https://img.shields.io/badge/discord-join-5865F2?style=flat-square&logo=discord&logoColor=white&labelColor=0A0A23" alt="Discord"></a>
</p>

## Why Prompt-Driven Development

<p align="center">
  <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-why-light.gif" alt="Animated timeline: ship 4 times faster with about 80 percent less AI spend" width="890">
</p>

<p align="center"><sub>Model of one task with five prompt mistakes. Not a benchmark — your numbers will differ.</sub></p>

- **Catch mistakes before coding:** Preview your app, CLI, or API directly from your prompts.
- **Skip hours of rework:** Fix a wrong idea in minutes instead of looping through full code-and-review rounds.
- **Prove the real code:** Prompts stay the source of truth, and automated checks verify your implementation matches.

## How it works

<p align="center">
  <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png" alt="Step 1: ask your agent. Step 2: try a working preview before coding. Step 3: ship verified code." width="890">
</p>

- **You talk, your agent runs PDD:** No new CLI workflow to memorize.
- **Try before you commit to code:** Click through the preview and adjust the spec until it feels right.
- **Ship one verified pull request:** Approve the spec, and your agent builds, runs tests, and opens one PR.

## Quick start

1. **Paste this into Codex or Claude Code to install and set up:**

   ```text
   Install pdd-cli (`uv tool install pdd-cli`), run `pdd setup --yes`, and run `pdd init` in this repository.
   ```

   Or run in your terminal:

   ```sh
   uv tool install pdd-cli && pdd setup && pdd init
   ```

2. **Open a new chat in your repository and build in prompt space:**

   ```text
   /pdd Build a paper-trading portfolio app with a stock watchlist, buy and sell orders, and profit/loss tracking
   ```

   In Codex, type `$pdd` instead of `/pdd` (or tell your agent: *"build this in prompt space using the PDD CLI"*).

<sub><code>pipx install pdd-cli</code> and <code>pip install pdd-cli</code> work too. Upgrade with <code>uv tool upgrade pdd-cli &amp;&amp; pdd setup</code> or <code>pip install -U pdd-cli &amp;&amp; pdd setup</code>. Requires <a href="https://nodejs.org">Node.js</a> 22.16+ on your <code>PATH</code> and Git. Install <code>pdd-cli</code>: plain <code>pdd</code> on PyPI is a different project.</sub>

## Access

- **Local workflow needs no account:** Setup, the `/pdd` skill, offline lint, and real-code verification run free on your machine.
- **Hosted Prompt Interpreter (Step 2):** Sign in at [promptdriven.ai/login](https://promptdriven.ai/login) with the GitHub account your [GitHub CLI](https://cli.github.com) uses (`gh auth login`) to check access or join the waitlist.
- **Fast activation:** Approved accounts connect within 1 minute.

## Docs

- [**Usage guide**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md) — Full walkthrough from install to pull request.
- [**CLI reference**](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) — Every command, flag, and option.
- [**Prompting guide**](https://github.com/promptdriven/pdd/blob/main/skills/pdd/references/prompting.md) — How to write prompts and user stories that produce clean code.
- [**Troubleshooting**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md#13-troubleshooting) — Fixes for common setup and interpreter errors.
- [**Contributing**](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md) — Develop locally, run tests, and open a pull request.

[GitHub](https://github.com/promptdriven/pdd) · [Discord](https://discord.gg/Yp4RTh8bG7) · [Releases](https://github.com/promptdriven/pdd/releases) · [promptdriven.ai](https://promptdriven.ai) · [MIT license](https://github.com/promptdriven/pdd/blob/main/LICENSE)

<sub>Have <code>pdd-cli</code> 0.0.x? Version 0.1 is a different tool with other commands. Stay on 0.0.x with <code>pip install "pdd-cli&lt;0.1"</code>.</sub>
