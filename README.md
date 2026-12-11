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
  PDD runs inside Claude Code, Codex, and Antigravity — design, verify, and run behavior in plain-English prompts before generating code.
</p>

<p align="center">
  <a href="https://www.npmjs.com/package/@promptdriven/pdd"><img src="https://img.shields.io/npm/v/%40promptdriven%2Fpdd?style=flat-square&label=npm&labelColor=0A0A23&color=0891B2" alt="npm version"></a>
  <a href="https://pypi.org/project/pdd-cli/"><img src="https://img.shields.io/pypi/v/pdd-cli?style=flat-square&label=pypi&labelColor=0A0A23&color=0891B2" alt="PyPI version"></a>
  <a href="https://github.com/promptdriven/pdd/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/promptdriven/pdd/ci.yml?branch=main&style=flat-square&label=ci&labelColor=0A0A23" alt="CI status"></a>
  <a href="https://github.com/promptdriven/pdd/blob/main/LICENSE"><img src="https://img.shields.io/github/license/promptdriven/pdd?style=flat-square&label=license&labelColor=0A0A23&color=0891B2" alt="MIT license"></a>
  <a href="https://discord.gg/Yp4RTh8bG7"><img src="https://img.shields.io/badge/discord-join-5865F2?style=flat-square&logo=discord&logoColor=white&labelColor=0A0A23" alt="Discord"></a>
</p>

## Why Prompt-Driven Development

- **Catch mistakes before coding:** Run your UI screen, CLI, or HTTP API directly from plain-English prompts on the Prompt Interpreter before writing implementation code.
- **Keep prompts readable and visual:** Every prompt has a clean human-first structure, deterministic `<stem>.prompt.svg` visual cards from `pdd draw`, and `.ui.svg` mockups for UI screens.
- **Prove the real code:** Prompts stay the source of truth with top-of-file `// Prompt:` ownership headers, and `pdd prove` verifies real code against real user paths.

## How it works

```mermaid
flowchart LR
  ask["1. Ask /pdd in your agent"] --> prompt["2. Author prompt, Story & cards"]
  prompt --> run["3. Lint, test & run live"]
  run --> code["4. Approve, build & pdd prove"]
```

1. **Runs inside your coding agent:** Keep working in **Claude Code**, **Codex**, **Antigravity**, or **Gemini CLI** using `/pdd` (`$pdd` in Codex) and `/autopilot` (`$autopilot` in Codex).
2. **Verify behavior in Prompt Space:** Run offline `pdd draw` and `pdd lint`, check Stories with `pdd test`, and click through or invoke live previews with `pdd run` before any code exists.
3. **Ship verified code:** Once the behavior is right, your agent implements the code, proves it against the real user surface with `pdd prove`, and opens one PR when you ask.

<a id="install"></a>
<a id="access"></a>

## Quick start

1. **Install `pdd` and run setup:**

   Paste this into **Claude Code**, **Codex**, or **Antigravity**:

   ```text
   Install and set up pdd-cli
   ```

   Or run directly in your terminal:

   ```sh
   npm install -g @promptdriven/pdd && pdd setup
   ```

   Python/PyPI install: `uv tool install pdd-cli && pdd setup` (or `pip install pdd-cli && pdd setup`).

   `pdd` ships as a compiled native Rust binary. Offline CLI commands (`pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd init`, `pdd prove`, `pdd accounts`, `pdd setup`) run natively with zero Node calls. Installing from npm or running hosted Prompt Interpreter commands (`pdd test`, `pdd run`, `pdd mcp`) and Client JIT requires **Node.js >= 22.16.0**.

2. **Connect Prompt Interpreter access (optional):**

   Local PDD works offline with no account. For live runs and `pdd test`, authenticate GitHub (`gh auth login`), then request or confirm access:

   ```sh
   pdd request-access --status
   ```

   Or sign in at [promptdriven.ai/login](https://promptdriven.ai/login) with the same GitHub account. Approved accounts connect within 1 minute.

3. **Start a new chat in any repository and run `/pdd`:**

   ```text
   /pdd Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button
   ```

   <sub>In Codex, type <code>$pdd</code> instead of <code>/pdd</code>.</sub>

## Everyday CLI commands

| Command | What it does |
|---|---|
| `pdd setup` | Install `/pdd` and `/autopilot` skills, check prerequisites, and register MCP tools. |
| `pdd draw` | Render deterministic `<stem>.prompt.svg` cards offline (`--check` verifies freshness). |
| `pdd lint` | Run fast offline structural, SVG, and scenario checks (`--ai` adds advisory AI review). |
| `pdd test` | Check Stories against prompts on the Prompt Interpreter (`--jit` runs compiled ops locally). |
| `pdd run .` | Run the project live on the Prompt Interpreter (shorthand: `pdd .` or `pdd prompts/<app>.prompt.md`). |
| `pdd prove` | Verify offline diff lint, repo tests, and real-path checks against the base branch. |
| `pdd doctor` | Check installs, Node.js >= 22.16.0, skills, MCP configs, and `gh` sign-in. |

## Cloud account wrappers & Autopilot

<a id="autopilot-on-your-own-repository"></a>

- **Cloud account wrappers:** Launch your installed agents through PDD Cloud seats while leaving personal logins untouched: `pdd claude`, `pdd codex`, and `pdd agy` (also `pdd-claude`, `pdd-codex`, `pdd-agy`). Manage pools with `pdd accounts`.
- **Autopilot:** Turn open GitHub issues into verified, reviewed pull requests in isolated Git worktrees with `/autopilot` (`$autopilot` in Codex) — running on native subagents by default and upgrading automatically to Herdr Mission-Control when you run `pdd install herdr`. Run `pdd autopilot` for a quick offline guide and `pdd metrics` for your PR scorecard. See the [Autopilot guide](docs/AUTOPILOT.md).

## How PDD itself is built

This repository is structured as a PDD project across a 10-crate Rust workspace (`crates/pdd-*`), a thin Node.js launcher (`bin/`), the Client JIT & runtime runner host (`runtime-jit/`), and two bundled skills (`skills/pdd/` and `skills/autopilot/`):

- [**Architecture**](product/architecture.md) — System diagram, parts, journeys, and design rules.
- [**Product map**](product/map.md) — Parts, Stories, and journeys.
- [**Product plan**](product/plan.md) — Boundaries, runs, and prompt ownership.
- [**Contracts index**](contracts/world.md) — Shared state writers and topic contracts.

<a id="when-something-goes-wrong"></a>

## Documentation

- [**Documentation index**](docs/index.md) — Full map of guides, contracts, and skill references.
- [**Usage guide**](docs/USAGE.md) — From install to pull request in five steps.
- [**Prompting guide**](docs/PROMPTING.md) — Plain-English prompts, `.prompt.svg` cards, Stories, and reviews.
- [**CLI reference**](docs/cli.md) — Everyday cheat sheet and every `pdd` command.
- [**Build a whole product**](docs/build-a-whole-product.md) — Multi-part maps, plans, topic contracts, and journeys.
- [**Autopilot**](docs/AUTOPILOT.md) — Autonomous GitHub issue-to-PR workflows.
- [**Troubleshooting**](docs/TROUBLESHOOTING.md) — Run `pdd doctor`, then find your fix.
- [**Contributing**](CONTRIBUTING.md) — Build the Rust workspace, run `npm test`, and open a PR.

[Discord](https://discord.gg/Yp4RTh8bG7) · [Releases](https://github.com/promptdriven/pdd/releases) · [promptdriven.ai](https://promptdriven.ai) · [MIT license](LICENSE)

## Contributors

<a href="https://github.com/promptdriven/pdd/graphs/contributors">
  <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-contributors.png" alt="Contributors to promptdriven/pdd">
</a>
