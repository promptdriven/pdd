<p align="center">
  <a href="https://promptdriven.ai">
    <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-banner-light.png" alt="Prompt Driven: The Last Programming Language" width="890">
  </a>
</p>

<p align="center">
  <strong>Run your prompts before code exists.</strong><br>
  Use Prompt Space in Codex, Claude Code, Gemini CLI, or Antigravity to program and verify behavior in plain English.
</p>

<p align="center">
  <a href="https://pypi.org/project/pdd-cli/"><img src="https://img.shields.io/pypi/v/pdd-cli?style=flat-square&label=pypi&labelColor=0A0A23&color=0891B2" alt="PyPI version"></a>
  <a href="https://www.npmjs.com/package/@promptdriven/pdd"><img src="https://img.shields.io/npm/v/%40promptdriven%2Fpdd?style=flat-square&label=npm&labelColor=0A0A23&color=0891B2" alt="npm version"></a>
  <a href="https://github.com/promptdriven/pdd/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/promptdriven/pdd/ci.yml?branch=main&style=flat-square&label=ci&labelColor=0A0A23" alt="CI status"></a>
  <a href="https://github.com/promptdriven/pdd/blob/main/LICENSE"><img src="https://img.shields.io/github/license/promptdriven/pdd?style=flat-square&label=license&labelColor=0A0A23&color=0891B2" alt="MIT license"></a>
  <a href="https://discord.gg/Yp4RTh8bG7"><img src="https://img.shields.io/badge/discord-join-5865F2?style=flat-square&logo=discord&logoColor=white&labelColor=0A0A23" alt="Discord"></a>
</p>

## Why Prompt-Driven Development

- **Catch mistakes before coding:** Preview your app, CLI, or API directly from your prompts.
- **Skip hours of rework:** Fix wrong ideas in prompts instead of looping through full code-and-review rounds.
- **Prove the real code:** Prompts stay the source of truth, and automated checks verify your code matches the prompts.

## How it works

- **Runs inside your coding agent:** Keep working in Codex, Claude Code, Gemini CLI, or Antigravity with `/pdd` (`$pdd` in Codex) and `/autopilot` (`$autopilot` in Codex).
- **Test behavior before writing code:** Run live previews on the Prompt Interpreter (`pdd .`, `pdd test`) and adjust prompts until every Story passes.
- **Ship verified code:** Once your prompts feel right, build the code, run `pdd lint`, `pdd draw --check`, and `pdd prove`, and open a PR when ready.

## Quick start

1. **Install the native wheel and run setup:**

   ```sh
   uv tool install pdd-cli && pdd setup
   ```

   <sub>Or with pip: <code>pip install pdd-cli &amp;&amp; pdd setup</code>. Prebuilt native wheels ship for macOS, Linux (x64, arm64), and Windows x64.</sub>

2. **Sign in for live previews:** Run `gh auth login`, then run `pdd request-access` to apply for PDD Cloud access. Check your approval with `pdd request-access --status`. Offline PDD commands need no account.

3. **Open a new chat in Codex, Claude Code, Gemini CLI, or Antigravity and run:**

   ```text
   /pdd Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button
   ```

   <sub>In Codex, type <code>$pdd</code> instead of <code>/pdd</code>.</sub>

## PDD Accounts

<p align="center">
  <img alt="PDD Accounts: about $100 (+11%) of extra work each month from the same bill using expiry-first seat optimization, automatic switching at limits, and isolated revocable team access" src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-accounts-light.png" width="890">
</p>

<p align="center"><sub>Example model of 10 seats ($900/mo) with expiry-first scheduling and saved resets. Not a guarantee — your results will differ.</sub></p>

PDD Accounts helps you get more from the Codex, Claude Code, and Antigravity plans you already pay for. Each login you add is a seat, and PDD shows the usage left on each one.

- **Use first what you lose first:** PDD starts new Codex sessions on the seat whose weekly quota, free credits, or saved usage reset expires soonest. By default, PDD can also use a Codex seat's saved resets, and the credits already on that seat, free or paid, when its quota is out. This is also so for teammates who use the seat. The seat's owner can turn each of these off.
- **Switch at the limit:** When a seat hits its 5-hour or weekly limit, PDD picks another ready seat for the same agent. Codex can resume the same session; Claude Code and Antigravity switch the next time you open them.
- **Share access, not your login:** Teammates use your seat through PDD, so they never get your password, OAuth token, or sign-in email. Revoke access or check the audit log anytime.
- **Keep seats isolated:** Each seat stays separate from your personal agent logins, and PDD redacts secrets from terminal output.

```sh
pdd accounts add --provider codex
pdd accounts
pdd codex
```

<sub>Open your agent with <code>pdd codex</code>, <code>pdd claude</code>, or <code>pdd agy</code> (Antigravity) so PDD can pick the seat. Run <code>pdd accounts --help</code> for sharing and other options.</sub>

## Runtime requirements

- **Offline commands** (`pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd prove`, `pdd init`, `pdd autopilot`, `pdd help`), read-only **`pdd doctor`** (local checks, OS hosts-file check, and bounded unauthenticated strict-TLS Cloud Accounts probe), and **PDD Accounts** (`pdd accounts`, `pdd codex`, `pdd claude`, `pdd agy`) run natively from the compiled Rust binary in the wheel with **no Node.js required** by PDD itself.
- **Hosted Prompt Interpreter & Client JIT commands** (`pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd lint --remote`, `pdd mcp`, `pdd jit ...`, `pdd test --jit`) require **Node.js >= 22.16.0** (`pdd setup` pre-stages `@promptdriven/runtime-client`). Client JIT also uses the local host from the npm package (`runtime-jit/`), or `PDD_JIT_BRIDGE_PATH` pointing to its `runtime-jit/bridge.mjs`.

## Docs

- [**Usage guide**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md) — From install to pull request in five steps.
- [**Prompting guide**](https://github.com/promptdriven/pdd/blob/main/docs/PROMPTING.md) — Real examples of prompts and Stories, and how to review them.
- [**CLI reference**](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) — Everyday commands and complete reference.
- [**Autopilot**](https://github.com/promptdriven/pdd/blob/main/docs/AUTOPILOT.md) — Let PDD work on your GitHub issues automatically.
- [**Troubleshooting**](https://github.com/promptdriven/pdd/blob/main/docs/TROUBLESHOOTING.md) — Run `pdd doctor`, then find your fix.
- [**Contributing**](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md) — Build, test, and open a pull request.

[GitHub](https://github.com/promptdriven/pdd) · [Discord](https://discord.gg/Yp4RTh8bG7) · [Releases](https://github.com/promptdriven/pdd/releases) · [promptdriven.ai](https://promptdriven.ai) · [MIT license](https://github.com/promptdriven/pdd/blob/main/LICENSE)

<sub>Need the legacy Python <code>0.0.x</code> CLI? Pin it with <code>pip install "pdd-cli&lt;0.1"</code>.</sub>
