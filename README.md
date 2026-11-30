<p align="center">
  <a href="https://promptdriven.ai">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-dark.png">
      <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-light.png">
      <img alt="Prompt Driven: The Last Programming Language" src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-light.png" width="890">
    </picture>
  </a>
</p>

<p align="center">
  <strong>Try your features before code exists.</strong><br>
  PDD is Prompt-Driven Development for your coding agent.<br>
  Works with Claude Code, Codex, and Antigravity.
</p>

<p align="center">
  <a href="https://www.npmjs.com/package/@promptdriven/pdd"><img src="https://img.shields.io/npm/v/%40promptdriven%2Fpdd?style=flat-square&label=npm&labelColor=0A0A23&color=0891B2" alt="npm version"></a>
  <a href="https://pypi.org/project/pdd-cli/"><img src="https://img.shields.io/pypi/v/pdd-cli?style=flat-square&label=pypi&labelColor=0A0A23&color=0891B2" alt="PyPI version"></a>
  <a href="https://github.com/promptdriven/pdd/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/promptdriven/pdd/ci.yml?branch=main&style=flat-square&label=ci&labelColor=0A0A23" alt="CI status"></a>
  <a href="https://github.com/promptdriven/pdd/blob/main/LICENSE"><img src="https://img.shields.io/github/license/promptdriven/pdd?style=flat-square&label=license&labelColor=0A0A23&color=0891B2" alt="MIT license"></a>
  <a href="https://discord.gg/Yp4RTh8bG7"><img src="https://img.shields.io/badge/discord-join-5865F2?style=flat-square&logo=discord&logoColor=white&labelColor=0A0A23" alt="Discord"></a>
  <a href="https://github.com/promptdriven/pdd/tree/main/prompts"><img src="https://img.shields.io/badge/source-English%20prompts-8C47FF?style=flat-square&labelColor=0A0A23" alt="Source: English prompts"></a>
</p>

## Why Prompt-Driven Development

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-why-dark.gif">
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-why-light.gif">
    <img alt="Animated timeline: ship 4 times faster with about 80 percent less AI spend" src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-why-light.gif" width="890">
  </picture>
</p>

<p align="center"><sub>Model of one task with five prompt mistakes. Not a benchmark — your numbers will differ.</sub></p>

- **Catch mistakes before coding:** Preview your app, CLI, or API directly from your prompts.
- **Skip hours of rework:** Fix a wrong idea in minutes instead of looping through full code-and-review rounds.
- **Prove the real code:** Prompts stay the source of truth, and automated checks verify your implementation matches.

## How it works

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-dark.png">
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png">
    <img alt="Step 1: ask your agent. Step 2: try a working preview before coding. Step 3: ship verified code." src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png" width="890">
  </picture>
</p>

- **You talk, your agent runs PDD:** No new CLI workflow to memorize.
- **Try before you commit to code:** Click through the preview and adjust the spec until it feels right.
- **Ship one verified pull request:** Approve the spec, and your agent builds, runs tests, and opens one PR.

<a id="install"></a>

## Quick start

1. **Paste this into Codex or Claude Code to install and set up:**

   ```text
   Install @promptdriven/pdd globally (`npm install -g @promptdriven/pdd`), run `pdd setup --yes`, and run `pdd init` in this repository.
   ```

   Or run in your terminal:

   ```sh
   npm install -g @promptdriven/pdd && pdd setup && pdd init
   ```

2. **Open a new chat in your repository and build in prompt space:**

   ```text
   /pdd Build a paper-trading portfolio app with a stock watchlist, buy and sell orders, and profit/loss tracking
   ```

   In Codex, type `$pdd` instead of `/pdd` (or tell your agent: *"build this in prompt space using the PDD CLI"*).

<sub>Python users can run <code>uv tool install pdd-cli</code> (or <code>pip install pdd-cli</code>) instead. Upgrade npm installs with <code>pdd upgrade</code>; upgrade PyPI installs with <code>uv tool upgrade pdd-cli &amp;&amp; pdd setup</code> or <code>pip install -U pdd-cli &amp;&amp; pdd setup</code>. Requires <a href="https://nodejs.org">Node.js</a> 22.16+ and Git. Install <code>@promptdriven/pdd</code> or <code>pdd-cli</code>: plain <code>pdd</code> is a different project.</sub>

## Access

- **Local workflow needs no account:** Setup, the `/pdd` skill, offline lint, and real-code verification run free on your machine.
- **Hosted Prompt Interpreter (Step 2):** Sign in at [promptdriven.ai/login](https://promptdriven.ai/login) with the GitHub account your [GitHub CLI](https://cli.github.com) uses (`gh auth login`) to check access or join the waitlist.
- **Fast activation:** Approved accounts connect within 1 minute.

<a id="autopilot-on-your-own-repository"></a>
<a id="when-something-goes-wrong"></a>

## Docs

- [**Usage guide**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md) — Full walkthrough from install to pull request.
- [**CLI reference**](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) — Every command, flag, and option.
- [**Prompting guide**](https://github.com/promptdriven/pdd/blob/main/skills/pdd/references/prompting.md) — How to write prompts and user stories that produce clean code.
- [**Autopilot**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md#23-start-autopilot-on-your-repository) — Run GitHub issues automatically on your own repository.
- [**Troubleshooting**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md#13-troubleshooting) — Fixes for common setup and interpreter errors.
- [**Contributing**](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md) — Develop locally, run tests, and open a pull request.

[Discord](https://discord.gg/Yp4RTh8bG7) · [Releases](https://github.com/promptdriven/pdd/releases) · [promptdriven.ai](https://promptdriven.ai) · [MIT license](https://github.com/promptdriven/pdd/blob/main/LICENSE)

## Contributors

<a href="https://github.com/promptdriven/pdd/graphs/contributors">
  <img src="https://contrib.rocks/image?repo=promptdriven/pdd" alt="Contributors to promptdriven/pdd">
</a>
