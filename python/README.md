<p align="center">
  <a href="https://promptdriven.ai">
    <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-light.png" alt="Prompt Driven: The Last Programming Language" width="890">
  </a>
</p>

<p align="center">
  <strong>Run your prompts before code exists.</strong><br>
  <code>pdd-cli</code> runs inside Claude Code, Codex, and Antigravity — program and verify behavior in plain English prompts before generating code.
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
- **Skip hours of rework:** Fix wrong ideas in prompts instead of looping through full code-and-review rounds.
- **Prove the real code:** Prompts stay the source of truth, and automated checks verify your code matches the prompts.

## How it works

<p align="center">
  <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png" alt="Step 1: ask your agent. Step 2: run a working preview before coding. Step 3: ship verified code." width="890">
</p>

- **Runs inside your coding agent:** Keep working in Claude Code, Codex, or Antigravity (`agy` / `pdd agy`) — no new harness or CLI workflow to memorize.
- **Test behavior before writing code:** Click through the live preview and adjust your prompts until it feels right.
- **Ship verified code:** Once your prompts feel right, your agent builds the code, verifies it against your prompts, and can open a PR when you're ready.

## Quick start

1. **Paste this into Claude Code, Codex, or Antigravity:**

   ```text
   Install and set up pdd-cli
   ```

   <sub>Or run in your terminal: <code>uv tool install pdd-cli &amp;&amp; pdd setup</code> (or <code>pip install pdd-cli &amp;&amp; pdd setup</code>). Wheels for macOS, Linux (x64, arm64) and Windows x64. Launch agents through PDD Cloud with <code>pdd claude</code>, <code>pdd codex</code>, or <code>pdd agy</code>.</sub>

2. **Sign in to PDD Cloud:** Run `gh auth login`, then sign in at [promptdriven.ai/login](https://promptdriven.ai/login) with the same GitHub account. Approved accounts connect within 1 minute. *(Offline checks such as `pdd lint` and `pdd prove` also work locally.)*

3. **Open a new chat in any repo and run:**

   ```text
   /pdd Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button
   ```

   <sub>Works with <code>/pdd</code> in Claude Code and Antigravity, or <code>$pdd</code> in Codex.</sub>

The wheel needs no Node.js. Opt-in Client JIT (`pdd jit ...`, `pdd test --jit`) needs Node.js 22+ and the Client JIT host from the npm package (`runtime-jit/`): install `@promptdriven/pdd` from npm, or set `PDD_JIT_BRIDGE_PATH` to its `runtime-jit/bridge.mjs`.

## Docs

- [**Usage guide**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md) — From install to pull request in five steps.
- [**Prompting guide**](https://github.com/promptdriven/pdd/blob/main/docs/PROMPTING.md) — Real examples of prompts and Stories, and how to review them.
- [**CLI reference**](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) — A 7-command cheat sheet, then every command.
- [**Autopilot**](https://github.com/promptdriven/pdd/blob/main/docs/AUTOPILOT.md) — Let PDD work on your GitHub issues automatically.
- [**Troubleshooting**](https://github.com/promptdriven/pdd/blob/main/docs/TROUBLESHOOTING.md) — Run `pdd doctor`, then find your fix.
- [**Contributing**](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md) — Set up in 2 minutes, run the tests, and open a pull request.

[GitHub](https://github.com/promptdriven/pdd) · [Discord](https://discord.gg/Yp4RTh8bG7) · [Releases](https://github.com/promptdriven/pdd/releases) · [promptdriven.ai](https://promptdriven.ai) · [MIT license](https://github.com/promptdriven/pdd/blob/main/LICENSE)

<sub>Have <code>pdd-cli</code> 0.0.x? Version 0.1 is a different tool with other commands. Stay on 0.0.x with <code>pip install "pdd-cli&lt;0.1"</code>.</sub>
