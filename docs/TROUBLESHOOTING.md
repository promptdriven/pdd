# Troubleshooting

**Start here.** Run one read-only command:

```sh
pdd doctor
```

It checks Node.js, your `pdd` install, competing `pdd` binaries, the `/pdd` skill, MCP configs, and `gh` sign-in — and prints the exact fix for each problem. It changes nothing.

Still stuck? Find your message in the tables below.

## Install and PATH

| You see | Do this |
|---|---|
| `command not found: pdd` | Install `pdd`: `npm install -g @promptdriven/pdd && pdd setup`, then open a new terminal. |
| `pdd` says the native package `@promptdriven/pdd-<platform>` is missing | npm skipped the package that holds the `pdd` program. Run the reinstall command that `pdd` prints, for example `npm install -g @promptdriven/pdd@latest --include=optional`. |
| `pdd --version` prints `pdd, version 0.0.` and a number | The old Python `pdd` (0.0.x) comes first on your `PATH`. See [Two pdd commands on one machine](#two-pdd-commands-on-one-machine). |
| `npm error code EEXIST` on `bin/pdd` | The unrelated unscoped npm package `pdd` owns `bin/pdd`. Run `npm uninstall -g pdd && npm install -g @promptdriven/pdd`. Do not use `--force`. |
| `npm error code EACCES` | Your global npm folder is owned by root. Use a Node version manager (Volta, nvm, or fnm). Do not use `sudo`. |
| `npm outdated -g` shows `pdd` with an unknown version | That is the unrelated unscoped package. Ignore it and do not run `npm update -g`. Update with `pdd update`. |

## The agent does not know `/pdd`

| You see | Do this |
|---|---|
| Agent does not recognize `/pdd` | Run `pdd setup`, then start a brand-new chat so your agent loads the skill. |
| `/pdd` does nothing in Codex | In Codex, type `$pdd`. |
| Agent uses an outdated PDD skill | Run `pdd update` (or `pdd setup`) and start a new chat. `pdd --version` warns when the skill is older than `pdd`. |
| `pdd` says an agent is not installed or signed in | Install and sign in to the agent (`claude`, `codex login`, or `agy` / `pdd agy`), or pass `--agent NAME`. |

## Live preview and `pdd test`

Live prompt runs (`pdd .`) and `pdd test` run on the PDD Prompt Interpreter and require GitHub sign-in (`gh auth login`) plus an approved PDD Cloud account. Local checks (`pdd lint`, `pdd status`, `pdd prove`) work offline without an account.

| `pdd` prints | Do this |
|---|---|
| A message about GitHub sign-in | Run `gh auth login` and confirm with `gh auth status`. |
| `Your GitHub account does not have PDD interpreter access yet.` | Sign in at [promptdriven.ai/login](https://promptdriven.ai/login) with the same GitHub account `gh` uses. Approved accounts connect within 1 minute. |
| `Your GitHub login NAME is not on the PDD interpreter invite list yet.` | Ask the PDD team on [Discord](https://discord.gg/Yp4RTh8bG7) to add your GitHub login. |
| `PDD Cloud could not confirm your access. Try again in a minute.` | Temporary hiccup — run the same command again in a minute. |
| `Please update pdd` | Run `pdd update`. |
| `No tests found` | Read the lines printed below it — usually a Story is missing `tests/<slug>.json`, or a prompt filename does not end in `.prompt.md`. Ask your agent to fix the files. |
| Exit code `3` (still running / interrupted) | Run `pdd test --read` once to resume waiting. Do not resend the same check. |
| Exit code `4` (refused) | A file rule or schema check stopped upload before spending AI calls. Run `pdd lint` or `pdd test --files` and fix the file named in the error. |

See [Exit codes](cli.md#exit-codes) for all `pdd test`, `pdd prove`, and `pdd doctor` exit codes.

## Git

| You see | Do this |
|---|---|
| A message about `git rev-parse --show-toplevel` | You are outside a Git repository. `cd` into your clone (or run `git init`). |
| A message about `refs/remotes/origin/...` or missing base | Run `git fetch origin`. |
| `git push` asks for a password | Run `gh auth setup-git`. |

## Two pdd commands on one machine

The old Python `pdd` (0.0.x) and this `pdd` both install a `pdd` command. Only the first one on your `PATH` runs. Check what your shell sees:

```sh
which -a pdd
"$(npm prefix -g)/bin/pdd" --version
```

Pick one fix:

- **Keep both:** Call this tool by its full path (`"$(npm prefix -g)/bin/pdd"`).
- **Remove the old 0.0.x tool:** Run the uninstall command for whichever tool installed it, then clear your shell cache (`hash -r` in bash, `rehash` in zsh):

```sh
uv tool uninstall pdd-cli
pipx uninstall pdd-cli
pip uninstall pdd-cli
hash -r
which -a pdd
```

<details>
<summary>The old pdd comes back after <code>conda activate</code></summary>

Activating an environment can put its bin directory ahead of npm on your `PATH`. Activate the environment first, then put npm's global bin first and clear the shell cache:

```sh
conda activate pdd
export PATH="$(npm prefix -g)/bin:$PATH"
hash -r
```

Autopilot calls the installed `pdd` directly, so `PATH` order affects only commands you type by hand.

</details>

<details>
<summary>Skills installed with <code>npx skills</code></summary>

| You see | Do this |
|---|---|
| `npx skills update -g` prints `No global skills tracked in lock file` | `pdd setup` installed the skill directly. Update with `pdd setup` or `pdd update`, or run `npx skills add promptdriven/pdd -g -a codex -a claude-code -y` once if you prefer `npx skills`. |
| `npx skills add ... -g` prints `Failed to install` for some agents | Some listed agents do not support global skills; Codex and Claude Code still succeed. Limit to those two with `-a codex -a claude-code`. |

</details>

## Still stuck?

- Ask on [Discord](https://discord.gg/Yp4RTh8bG7).
- File a clean issue with [Report a problem](ISSUES.md) (your agent can follow it for you).

> [!CAUTION]
> **Never paste tokens, passwords, private code, or Prompt Interpreter preview URLs (`.../s/...`) into GitHub issues or Discord.** Anyone with a preview link can use its session calls.
