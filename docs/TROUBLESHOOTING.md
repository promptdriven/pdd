# Troubleshooting

**Start here.** Run one read-only command:

```sh
pdd doctor
```

`pdd doctor` checks your `pdd` binary, Node.js (>= 22.16.0), competing `pdd` installs, login-shell PATH splits, legacy shell blocks, `/pdd` and `/autopilot` skills, MCP configs, `gh` sign-in, hosts-file overrides, and bounded strict-TLS Cloud Accounts reachability — and prints the exact fix for each problem without changing any files.

Still stuck? Find your message in the tables below.

## Install, Node.js, and PATH

| You see | Do this |
|---|---|
| `command not found: pdd` | Install `pdd`: `npm install -g @promptdriven/pdd && pdd setup` (requires Node.js >= 22.16.0) or `uv tool install pdd-cli && pdd setup`, then open a new terminal. |
| `pdd` says `@promptdriven/pdd-<platform>` is missing | npm skipped the platform package holding the native Rust binary. Run the reinstall command `pdd` prints, for example `npm install -g @promptdriven/pdd@latest --include=optional`. |
| `pdd --version` prints `pdd, version 0.0.` and a number | The old Python `pdd` (0.0.x) comes first on your `PATH`, shadowing the current Rust `pdd-cli` package. See [Two pdd commands on one machine](#two-pdd-commands-on-one-machine). |
| Node.js version warning or Client JIT / hosted interpreter error | Offline Rust commands (`pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd prove`, `pdd init`, `pdd autopilot`, `pdd help`) and native Rust Cloud & network commands (`pdd doctor`, `pdd setup`, `pdd update`, `pdd request-access`, `pdd accounts`, `pdd codex`/`pdd claude`/`pdd agy`, `pdd install herdr`, `pdd metrics`) run without Node. Hosted `pdd test`, `pdd .`, `pdd lint --remote`, `pdd mcp` (via `@promptdriven/runtime-client`), Client JIT (`pdd test --jit`), and npm installs require **Node.js >= 22.16.0**. Upgrade Node with Volta, nvm, or fnm. |
| `npm error code EEXIST` on `bin/pdd` | The unrelated unscoped npm package `pdd` owns `bin/pdd`. Run `npm uninstall -g pdd && npm install -g @promptdriven/pdd`. Do not use `--force`. |
| `npm error code EACCES` | Your global npm folder is owned by root. Use a Node version manager (Volta, nvm, or fnm). Do not use `sudo`. |
| `npm outdated -g` shows `pdd` with an unknown version | That is the unrelated unscoped package. Update with `pdd update`. |

## Prompt cards (`pdd draw`) and offline lint

| You see | Do this |
|---|---|
| `pdd draw --check` exits `1` (missing or stale `.prompt.svg`) | Run `pdd draw` to refresh SVGs in `.pdd/cards/` and update their prompt links, then re-run `pdd draw --check`. |
| Git ignores `.pdd/cards/` | Use `git check-ignore -v .pdd/cards/` to find the matching rule. Adjust it so Git includes the card directory. |
| `pdd draw` skips a prompt | Prompts without a `Takes`/`Returns` table under `<details><summary>Inputs, outputs &amp; dependencies</summary>` are skipped cleanly. Add an `## Interface` table if the prompt should emit a card. |
| `pdd lint` reports `referenced-contract-cap-exceeded` | Every contract link counts toward the 64 KiB cap, and links without a `#section` anchor load the whole file. Link specific `#section` anchors (such as `../../contracts/orders.md#order`) or split oversized contracts by topic. |
| `pdd lint` reports `svg-unsafe-content` or `svg-invalid-viewbox` | Keep `.ui.svg` drawings within the safe SVG allowlist (no `<script>`, `<foreignObject>`, `<filter>`, or `feDropShadow`) and set explicit unitless numeric `width` and `height` matching `viewBox`. |

## Coding agents (`/pdd`, `/autopilot`, and Cloud wrappers)

| You see | Do this |
|---|---|
| Agent does not recognize `/pdd` or `/autopilot` | Run `pdd setup`, then start a brand-new chat so **Codex**, **Claude Code**, **Gemini CLI**, or **Antigravity** loads the updated skills. |
| `/pdd` or `/autopilot` does nothing in Codex | In Codex, invoke `$pdd` or `$autopilot`. |
| Antigravity (`agy`) is missing skills or MCP registration | Confirm `agy` is on `PATH` (or `~/.gemini/config/mcp_config.json` exists) and run `pdd setup`. `pdd setup` installs skills into `~/.gemini/skills/` and `~/.gemini/config/skills/` and registers `mcpServers.pdd` in `~/.gemini/config/mcp_config.json`. |
| Agent uses an outdated PDD skill | Run `pdd update` (or `pdd setup`) and start a new chat. `pdd doctor` highlights stale or retired skill folders. |
| `/autopilot` does not detect Herdr Mission-Control | Install Herdr with `pdd install herdr` (pass `--dry-run` to preview). In a Herdr pane, run `pdd autopilot --json` and check `herdr_detected`, `herdr_session_active`, and `active_runner`. Check for `--no-herdr` or a profile that selects another runner. |
| `pdd` says an agent is not installed or signed in | Install and sign in to your agent (`codex login`, `claude`, `gemini`, or `agy`), or pass `--provider NAME` (for `pdd lint --ai`) or `--agent NAME` (for `pdd test --blind-build`). |
| Cloud seat error with `pdd codex`, `pdd claude`, or `pdd agy` | Run `pdd accounts status` to inspect lease health, cooling windows, or `reauth_required` seats, then re-authenticate or switch seats with `pdd accounts add` / `pdd accounts use`. |
| `pdd doctor` flags a legacy shell auto-switch block | Remove the `# >>> pdd accounts auto >>>` ... `# <<< pdd accounts auto <<<` block from `~/.zshrc`, `~/.bashrc`, or `~/.config/fish/config.fish` (or run `pdd uninstall` to remove all PDD artifacts). |
| `Cloud Accounts unreachable (wrong TLS certificate ...)` or `/etc/hosts ... overrides ...` | Run `pdd doctor`. Remove any stale `accounts.promptdriven.ai` entry in `/etc/hosts` (or `C:\Windows\System32\drivers\etc\hosts`), sign in to a captive Wi-Fi portal, or disconnect a VPN/proxy intercepting TLS. PDD refuses invalid certificates and keeps Cloud wrappers closed on TLS errors. |

## Live preview and `pdd test`

Live runs (`pdd .`), `pdd test`, `pdd lint --remote`, and `pdd mcp` run on the **Prompt Interpreter** (via `@promptdriven/runtime-client` and Node.js >= 22.16.0) and require GitHub sign-in plus an approved PDD Cloud account. Offline Rust commands (`pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd prove`, `pdd init`, `pdd autopilot`, `pdd help`) work locally with zero network calls and no account; `pdd doctor` runs read-only local checks plus one bounded unauthenticated TLS reachability check to Cloud Accounts.

| `pdd` prints | Do this |
|---|---|
| A message about GitHub sign-in | Run `gh auth login` and confirm with `gh auth status`. |
| `Your GitHub account does not have PDD interpreter access yet.` | Apply for PDD Cloud access with `pdd request-access`, check approval status with `pdd request-access --status`, or sign in at [promptdriven.ai/login](https://promptdriven.ai/login) with the same GitHub account `gh` uses. Approved accounts connect within 1 minute. |
| `Your GitHub login NAME is not on the PDD interpreter invite list yet.` | Apply for PDD Cloud access with `pdd request-access` (check status with `pdd request-access --status`) or ask the PDD team on [Discord](https://discord.gg/Yp4RTh8bG7). |
| `PDD Cloud could not confirm your access. Try again in a minute.` | Temporary hiccup — re-run the same command in a minute. |
| `Please update pdd` | Run `pdd update`. |
| `No tests found` | Read the lines printed below it — usually a Story is missing `tests/<slug>.json`, or a prompt filename does not end in `.prompt.md`. |
| Exit code `3` (still running / interrupted) | Run `pdd test --read` once to resume waiting. Do not resend the same check. |
| Exit code `4` (refused) | A file rule or validation check stopped upload before spending AI calls. Run `pdd lint` or `pdd test --files` and fix the file named in the error. |

See [Exit codes](cli.md#exit-codes) for all `pdd test`, `pdd prove`, and `pdd doctor` exit codes.

## Git

| You see | Do this |
|---|---|
| A message about `git rev-parse --show-toplevel` | You are outside a Git repository. `cd` into your clone (or run `git init`). |
| A message about `refs/remotes/origin/...` or missing base | Run `git fetch origin`. |
| `git push` asks for a password | Run `gh auth setup-git`. |

## Two pdd commands on one machine

The old Python `pdd` (`0.0.x`) and the current Rust `pdd-cli` package (`@promptdriven/pdd` on npm, `pdd-cli` 0.1+/0.2+ on PyPI) both install a `pdd` binary. Only the first one on your `PATH` runs. Check what your shell resolves:

```sh
which -a pdd
pdd doctor
"$(npm prefix -g)/bin/pdd" --version
```

Pick one fix:

- **Keep both:** Call this tool by its full path (`"$(npm prefix -g)/bin/pdd"`).
- **Remove the old 0.0.x Python install:** Run the uninstall command for whichever Python tool installed the `0.0.x` release, then clear your shell lookup cache (`hash -r` in bash, `rehash` in zsh):

```sh
uv tool uninstall pdd-cli
pipx uninstall pdd-cli
pip uninstall pdd-cli
hash -r
which -a pdd
```

Then install the current release (`npm install -g @promptdriven/pdd && pdd setup` or `uv tool install pdd-cli && pdd setup`).

<details>
<summary>The old 0.0.x pdd comes back after <code>conda activate</code></summary>

Activating an environment can place its bin directory ahead of npm on your `PATH`. Activate the environment first, then put npm's global bin first and clear the shell cache:

```sh
conda activate pdd
export PATH="$(npm prefix -g)/bin:$PATH"
hash -r
```

Run `which -a pdd` after activating an environment to confirm the current Rust `pdd` comes first.

</details>

<details>
<summary>Skills installed with <code>npx skills</code></summary>

| You see | Do this |
|---|---|
| `npx skills update -g` prints `No global skills tracked in lock file` | `pdd setup` installed the skills directly. Update with `pdd setup` or `pdd update`, or run `npx skills add promptdriven/pdd -g -a codex -a claude-code -y` once if you prefer `npx skills`. |
| `npx skills add ... -g` prints `Failed to install` for some agents | Some listed agents do not support global skills; Codex and Claude Code still succeed. Limit to those two with `-a codex -a claude-code`. |

</details>

## Still stuck?

- Ask on [Discord](https://discord.gg/Yp4RTh8bG7).
- Follow [File an issue](ISSUES.md) to open a clean bug report or feature request (your agent can follow it for you).

> [!CAUTION]
> **Never paste tokens, passwords, private code, or Prompt Interpreter preview URLs (`.../s/...`) into GitHub issues or Discord.** Anyone with a preview link can use its session calls.
