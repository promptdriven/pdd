<p align="center">
  <a href="https://promptdriven.ai">
    <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-light.png" alt="Prompt Driven: The Last Programming Language" width="890">
  </a>
</p>

<p align="center">
  <strong>Run your prompts before code exists.</strong><br>
  Build in plain English with Prompt Space inside Codex, Claude Code, Gemini CLI, and Antigravity, and get more from your AI plans with Free PDD Accounts.
</p>

<p align="center">
  <a href="https://pypi.org/project/pdd-cli/"><img src="https://img.shields.io/pypi/v/pdd-cli?style=flat-square&label=pypi&labelColor=0A0A23&color=0891B2" alt="PyPI version"></a>
  <a href="https://www.npmjs.com/package/@promptdriven/pdd"><img src="https://img.shields.io/npm/v/%40promptdriven%2Fpdd?style=flat-square&label=npm&labelColor=0A0A23&color=0891B2" alt="npm version"></a>
  <a href="https://github.com/promptdriven/pdd/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/promptdriven/pdd/ci.yml?branch=main&style=flat-square&label=ci&labelColor=0A0A23&color=0891B2" alt="CI status"></a>
  <a href="https://github.com/promptdriven/pdd/blob/main/LICENSE"><img src="https://img.shields.io/github/license/promptdriven/pdd?style=flat-square&label=license&labelColor=0A0A23&color=0891B2" alt="MIT license"></a>
  <a href="https://discord.gg/Yp4RTh8bG7"><img src="https://img.shields.io/badge/discord-join-5865F2?style=flat-square&logo=discord&logoColor=white&labelColor=0A0A23" alt="Discord"></a>
</p>

## Why Prompt-Driven Development

- **Catch mistakes before coding:** Preview your app, CLI, or API directly from plain-English prompts and `.ui.svg` drawings before generating code.
- **Skip hours of rework:** Fix wrong ideas in prompts instead of looping through full code-and-review rounds.
- **Prove the real code:** Prompts stay the source of truth, `pdd draw` renders scannable `<stem>.prompt.svg` cards, and `pdd prove` checks real code against your base branch.

## How it works

- **Runs inside your coding agent:** Keep working in Codex, Claude Code, Gemini CLI, or Antigravity with `/pdd` (`$pdd` in Codex) and `/autopilot` (`$autopilot` in Codex).
- **Test behavior before writing code:** Run live previews on the Prompt Interpreter (`pdd .`, `pdd test`) and adjust prompts until every Story passes.
- **Ship verified code:** Once your prompts feel right, build the code, verify it with `pdd lint`, `pdd draw --check`, and `pdd prove`, and open a PR when ready.

## Quick start

1. **Install the native wheel and run setup:**

   ```sh
   uv tool install pdd-cli && pdd setup
   ```

   <sub>Or with pip: <code>pip install pdd-cli &amp;&amp; pdd setup</code>. Prebuilt native wheels ship for macOS, Linux (x64, arm64), and Windows x64.</sub>

2. **Sign in for live previews (optional):** Run `gh auth login`, then run `pdd request-access` to apply for PDD Cloud access (check status anytime with `pdd request-access --status`). Offline PDD commands need no account.

3. **Open a new chat in Codex, Claude Code, Gemini CLI, or Antigravity and run:**

   ```text
   /pdd Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button
   ```

   <sub>In Codex, type <code>$pdd</code> instead of <code>/pdd</code>.</sub>

## Free PDD Accounts

Get more from the AI coding plans you already pay for. It is free to start at [promptdriven.ai](https://promptdriven.ai).

- **Keep working at the limit:** In Codex, Claude Code, and Antigravity, PDD switches to another seat when a 5-hour or weekly quota hits 100%.
- **Keep your own logins separate:** Each seat runs in its own managed home, so your personal `~/.codex/auth.json`, `~/.claude`, and Antigravity settings stay untouched.
- **Share and stay in control:** Check live quotas with `pdd accounts --verify`, share seats with teammates or your org without raw credentials, and let owners decide when to spend reset credits (`manual` by default).

```sh
pdd accounts add --provider codex
pdd accounts
pdd codex
```

<sub>Use <code>pdd claude</code> or <code>pdd agy</code> the same way. See the <a href="https://github.com/promptdriven/pdd/blob/main/docs/cli.md#advanced">CLI reference</a> for sharing, policies, and resets.</sub>

## Runtime requirements

- **Offline commands** (`pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd doctor`, `pdd prove`, `pdd init`, `pdd autopilot`, `pdd help`) and **PDD Accounts** (`pdd accounts`, `pdd codex`, `pdd claude`, `pdd agy`) run natively from the compiled Rust binary in the wheel with **no Node.js required**.
- **Hosted Prompt Interpreter & Client JIT commands** (`pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd lint --remote`, `pdd mcp`, `pdd jit ...`, `pdd test --jit`) require **Node.js >= 22.16.0** (`pdd setup` pre-stages `@promptdriven/runtime-client`). Client JIT also uses the local host from the npm package (`runtime-jit/`), or `PDD_JIT_BRIDGE_PATH` pointing to its `runtime-jit/bridge.mjs`.

## Docs

- [**Usage guide**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md) — From install to pull request in five steps.
- [**Prompting guide**](https://github.com/promptdriven/pdd/blob/main/docs/PROMPTING.md) — Real examples of prompts, `.prompt.svg` cards, and Stories.
- [**CLI reference**](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) — Everyday commands and complete reference.
- [**Autopilot**](https://github.com/promptdriven/pdd/blob/main/docs/AUTOPILOT.md) — Skills-only `/autopilot` with native subagents, optional `pdd install herdr`, and `pdd metrics`.
- [**Troubleshooting**](https://github.com/promptdriven/pdd/blob/main/docs/TROUBLESHOOTING.md) — Run `pdd doctor`, then find your fix.
- [**Contributing**](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md) — Build, test, and open a pull request.

[GitHub](https://github.com/promptdriven/pdd) · [Discord](https://discord.gg/Yp4RTh8bG7) · [Releases](https://github.com/promptdriven/pdd/releases) · [promptdriven.ai](https://promptdriven.ai) · [MIT license](https://github.com/promptdriven/pdd/blob/main/LICENSE)

<sub>Need the legacy Python <code>0.0.x</code> CLI? Pin it with <code>pip install "pdd-cli&lt;0.1"</code>.</sub>
