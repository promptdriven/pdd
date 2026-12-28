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
  <strong>Prompt files are source; code is generated output.</strong><br>
  <strong>Try the change in your existing repo before your agent writes it.</strong><br>
  Pick one module, describe the behavior in a <code>.prompt.md</code> file, run it alongside your code in Codex, Claude Code, or Antigravity, and check the same Stories again when you build.
</p>

<p align="center">
  <a href="https://www.npmjs.com/package/@promptdriven/pdd"><img src="https://img.shields.io/npm/v/%40promptdriven%2Fpdd?style=flat-square&label=npm&labelColor=0A0A23&color=0891B2" alt="npm version"></a>
  <a href="https://pypi.org/project/pdd-cli/"><img src="https://img.shields.io/pypi/v/pdd-cli?style=flat-square&label=pypi&labelColor=0A0A23&color=0891B2" alt="PyPI version"></a>
  <a href="https://github.com/promptdriven/pdd/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/promptdriven/pdd/ci.yml?branch=main&style=flat-square&label=ci&labelColor=0A0A23" alt="CI status"></a>
  <a href="https://github.com/promptdriven/pdd/blob/main/LICENSE"><img src="https://img.shields.io/github/license/promptdriven/pdd?style=flat-square&label=license&labelColor=0A0A23&color=0891B2" alt="MIT license"></a>
  <a href="https://discord.gg/Yp4RTh8bG7"><img src="https://img.shields.io/badge/discord-join-5865F2?style=flat-square&logo=discord&logoColor=white&labelColor=0A0A23" alt="Discord"></a>
</p>

<a id="access"></a>

## Install

```sh
npm i -g @promptdriven/pdd && pdd setup
```

Python (PyPI [`pdd-cli`](https://pypi.org/project/pdd-cli/)):

```sh
uv tool install pdd-cli && pdd setup
```

<sub>Also works with <code>pip install pdd-cli &amp;&amp; pdd setup</code>, or paste <code>Install and set up pdd-cli</code> into Codex, Claude Code, or Antigravity. Exact package names are <code>@promptdriven/pdd</code> on npm and <code>pdd-cli</code> on PyPI.</sub>

- **Node.js requirement:** npm installs, hosted Prompt Interpreter commands (`pdd .`, `pdd <PROMPT.md|STORY>`, `pdd test`, `pdd lint --remote`, `pdd mcp`), and Client JIT (`pdd test --jit`) require **Node.js >= 22.16.0** (see the [Usage guide](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md#1-install)).
- **Offline commands need no account:** `pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd prove`, `pdd init`, `pdd autopilot`, and `pdd help` run natively with zero network calls.
- **PDD Cloud access (for live previews and hosted `pdd test`):** Run `gh auth login`, review the terms, and run `pdd request-access` once. Check approval with `pdd request-access --status` (or wait with `pdd request-access --wait`), and sign in with the same GitHub account at [promptdriven.ai/login](https://promptdriven.ai/login).

## Try it in 2 minutes

1. **Try one rule change in your browser (no install):** Open the [Snake playground on promptdriven.ai](https://promptdriven.ai/#playground) (guided browser example), change a rule, and inspect the failing check.

2. **Run the Snake example from a clone of this repo** ([`examples/ui-screen-snake/`](https://github.com/promptdriven/pdd/tree/main/examples/ui-screen-snake)):

   ```sh
   # Offline checks (work immediately, no account needed)
   pdd lint examples/ui-screen-snake/
   pdd draw --check examples/ui-screen-snake/

   # Live preview on the Prompt Interpreter (after PDD Cloud approval)
   pdd --interpreter-only examples/ui-screen-snake/snake.prompt.md
   ```

   Click **Start** and confirm the first food dot raises the score from `0` to `1`. Keep session preview URLs private.

3. **Try one change in an existing repo with your coding agent:** Open a fresh chat in **Claude Code** or **Antigravity** and run `/pdd` (`$pdd` in **Codex**):

   ```text
   /pdd Pick one module, write its .prompt.md and failing Story, and run the preview before editing code
   ```

   Or start from scratch on a small app:

   ```text
   /pdd Build a Tic-Tac-Toe game with turn tracking, win highlighting, and a New Game button
   ```

   Once the preview behaves as intended, tell your agent to build in Code Space and check the native code against the same Stories with `pdd test` and `pdd prove`.

For the full five-step workflow — including running approved local code alongside prompts — see the [**Usage guide**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md) ([Try approved local code](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md#try-approved-local-code)) and the mixed-execution routing Story ([`user_stories/code-space-jit-routing.md`](https://github.com/promptdriven/pdd/blob/main/user_stories/code-space-jit-routing.md)).

## How it works

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-dark.png">
    <source media="(prefers-color-scheme: light)" srcset="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png">
    <img alt="Step 1: ask your agent. Step 2: try a working preview before coding. Step 3: ship verified code." src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-steps-light.png" width="890">
  </picture>
</p>

- **Keep prompts and Stories in Git:** Describe what one module promises in `prompts/*.prompt.md`, render deterministic interface cards offline with `pdd draw`, and state observable outcomes in `user_stories/*.md`.
- **Preview and test before writing code:** Run `pdd <PROMPT.md|STORY|.>` and `pdd test` on the Prompt Interpreter — or mixed with approved local code — to catch wrong assumptions before implementation.
- **Build and prove against the same Stories:** After you approve the behavior, your agent writes code, runs native tests and `pdd prove`, and opens a PR. You decide expected results and you merge.

### Set up with an AI agent

To install prerequisites and configure Codex and Claude Code in one command:

```sh
pdd setup --yes --agent codex,claude
```

`pdd setup` installs missing machine prerequisites (`git`, Node.js >= 22.16.0, `gh`), installs the `/pdd` and `/autopilot` skills, registers MCP tools, and writes Prompt Space notes for detected agents even while Cloud access is pending. It never signs in or accepts terms for you; run `pdd doctor` anytime to check local setup, hosts-file overrides, and Cloud Accounts TLS reachability.

## PDD Accounts

PDD Accounts lets you manage the **Codex**, **Claude Code**, and **Antigravity** plans you already pay for across your own emails, devices, and team seats. Each login you add is a seat, and PDD shows the usage left on each one.

- **Use first what expires soonest:** PDD starts new Codex sessions on the seat whose weekly quota, credits, or saved usage reset expires soonest. By default, PDD can also use a Codex seat's saved resets and credits already on that seat when quota runs out (including for teammates using the seat); the seat owner can turn each setting off.
- **Switch at limits:** When a seat hits its 5-hour or weekly limit, PDD picks another ready seat for the same agent. Codex can resume the same session; Claude Code and Antigravity switch the next time you open them.
- **Keep seats isolated and revocable:** Each seat stays separate from your personal agent logins, teammates never receive your password, OAuth token, or sign-in email, secrets are redacted from terminal output, and access can be revoked anytime with an audit log.

```sh
pdd accounts add --provider codex
pdd accounts
pdd codex
```

<sub>Open your agent with <code>pdd codex</code>, <code>pdd claude</code>, or <code>pdd agy</code> (Antigravity) so PDD can pick the seat. Run <code>pdd accounts --help</code> for sharing and policy options, or see <a href="https://promptdriven.ai/accounts">promptdriven.ai/accounts</a>.</sub>

<a id="autopilot-on-your-own-repository"></a>
<a id="when-something-goes-wrong"></a>

## Docs

- [**Usage guide**](https://github.com/promptdriven/pdd/blob/main/docs/USAGE.md) — From install to pull request in five steps.
- [**Prompting guide**](https://github.com/promptdriven/pdd/blob/main/docs/PROMPTING.md) — Real examples of prompts and Stories, and how to review them.
- [**CLI reference**](https://github.com/promptdriven/pdd/blob/main/docs/cli.md) — A 7-command cheat sheet, then every command.
- [**Snake example**](https://github.com/promptdriven/pdd/tree/main/examples/ui-screen-snake) — A complete UI screen prompt, `.ui.svg` mockup, and `.prompt.svg` interface card.
- [**Autopilot**](https://github.com/promptdriven/pdd/blob/main/docs/AUTOPILOT.md) — Let PDD work on your GitHub issues automatically.
- [**Troubleshooting**](https://github.com/promptdriven/pdd/blob/main/docs/TROUBLESHOOTING.md) — Run `pdd doctor`, then find your fix.
- [**Contributing**](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md) — Set up in 2 minutes, run the tests, and open a pull request.

[Discord](https://discord.gg/Yp4RTh8bG7) · [Releases](https://github.com/promptdriven/pdd/releases) · [promptdriven.ai](https://promptdriven.ai) · [MIT license](https://github.com/promptdriven/pdd/blob/main/LICENSE)

## Contributors

<a href="https://github.com/promptdriven/pdd/graphs/contributors">
  <img src="https://raw.githubusercontent.com/promptdriven/pdd/main/docs/assets/pdd-contributors.png" alt="Contributors to promptdriven/pdd">
</a>
