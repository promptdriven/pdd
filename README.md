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
  <strong>Run your prompts before code exists.</strong><br>
  Build in plain English with Prompt Space inside Claude Code, Codex, and Antigravity, and get more from your AI plans with Free PDD Accounts.
</p>

<p align="center">
  <a href="https://www.npmjs.com/package/@promptdriven/pdd"><img src="https://img.shields.io/npm/v/%40promptdriven%2Fpdd?style=flat-square&label=npm&labelColor=0A0A23&color=0891B2" alt="npm version"></a>
  <a href="https://pypi.org/project/pdd-cli/"><img src="https://img.shields.io/pypi/v/pdd-cli?style=flat-square&label=pypi&labelColor=0A0A23&color=0891B2" alt="PyPI version"></a>
  <a href="https://github.com/promptdriven/pdd/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/promptdriven/pdd/ci.yml?branch=main&style=flat-square&label=ci&labelColor=0A0A23" alt="CI status"></a>
  <a href="https://github.com/promptdriven/pdd/blob/main/LICENSE"><img src="https://img.shields.io/github/license/promptdriven/pdd?style=flat-square&label=license&labelColor=0A0A23&color=0891B2" alt="MIT license"></a>
  <a href="https://discord.gg/Yp4RTh8bG7"><img src="https://img.shields.io/badge/discord-join-5865F2?style=flat-square&logo=discord&logoColor=white&labelColor=0A0A23" alt="Discord"></a>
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
- **Skip hours of rework:** Fix wrong ideas in prompts instead of looping through full code-and-review rounds.
- **Prove the real code:** Prompts stay the source of truth, and automated checks verify your code matches the prompts.

## How it works

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-dark.png">
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png">
    <img alt="Step 1: ask your agent. Step 2: try a working preview before coding. Step 3: ship verified code." src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png" width="890">
  </picture>
</p>

- **Runs inside your coding agent:** Keep working in Claude Code, Codex, or Antigravity.
- **Test behavior before writing code:** Click through the live preview and adjust your prompts until it feels right.
- **Ship verified code:** Once your prompts feel right, your agent builds the code, verifies it against your prompts, and can open a PR when you're ready.

<a id="install"></a>
<a id="access"></a>

## Quick start

1. **Paste this into Claude Code, Codex, or Antigravity**

   ```text
   Install and set up pdd-cli
   ```

   <sub>Or run in your terminal: <code>npm install -g @promptdriven/pdd &amp;&amp; pdd setup</code> · Python/PyPI: <code>uv tool install pdd-cli &amp;&amp; pdd setup</code> (or <code>pip install pdd-cli &amp;&amp; pdd setup</code>). The npm install needs Node.js 22.16 or newer.</sub>

2. **Sign in for PDD Cloud.** Run `gh auth login`, then run `pdd request-access` to apply for Prompt Interpreter access. Check your approval with `pdd request-access --status` or sign in with the same GitHub account at [promptdriven.ai/login](https://promptdriven.ai/login). Offline checks such as `pdd lint` and `pdd draw --check` need no account.

3. **Open a new chat in any repo and run:**

   ```text
   /pdd Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button
   ```

   <sub>In Codex, type <code>$pdd</code> instead of <code>/pdd</code>.</sub>

### Set up with an AI agent

After it installs PDD, your agent runs one command:

```sh
pdd setup --yes --agent codex,claude
```

Setup installs everything that needs no person: git, Node.js 22, the GitHub CLI, Codex, Claude Code, the `/pdd` skills, and the MCP tools. It also writes the Prompt Space notes for detected agents even while access is unavailable. Then your agent works through GitHub sign-in, Prompt Interpreter access, and PDD Cloud accounts with you, one step at a time. It shows you each code and link, asks you to agree to the Terms of Service before it requests access, and `pdd doctor` checks local setup.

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

<a id="autopilot-on-your-own-repository"></a>
<a id="when-something-goes-wrong"></a>

## Docs

- [**Usage guide**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md) — From install to pull request in five steps.
- [**Prompting guide**](https://github.com/promptdriven/pdd/blob/main/docs/PROMPTING.md) — Real examples of prompts and Stories, and how to review them.
- [**CLI reference**](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) — A 7-command cheat sheet, then every command.
- [**Autopilot**](https://github.com/promptdriven/pdd/blob/main/docs/AUTOPILOT.md) — Let PDD work on your GitHub issues automatically.
- [**Troubleshooting**](https://github.com/promptdriven/pdd/blob/main/docs/TROUBLESHOOTING.md) — Run `pdd doctor`, then find your fix.
- [**Contributing**](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md) — Set up in 2 minutes, run the tests, and open a pull request.

[Discord](https://discord.gg/Yp4RTh8bG7) · [Releases](https://github.com/promptdriven/pdd/releases) · [promptdriven.ai](https://promptdriven.ai) · [MIT license](https://github.com/promptdriven/pdd/blob/main/LICENSE)

## Contributors

<a href="https://github.com/promptdriven/pdd/graphs/contributors">
  <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-contributors.png" alt="Contributors to promptdriven/pdd">
</a>
