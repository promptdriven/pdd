# Autopilot

Autopilot turns open GitHub issues into verified, reviewed pull requests inside isolated Git worktrees. For each issue, it triages read-only, fences files, builds the fix in a dedicated worktree, proves it live on the real user surface, runs a base-pinned blind review swarm, babysits CI, and opens one pull request — then waits for you to merge (or merges automatically in `mode: auto`).

> [!WARNING]
> **Autopilot write stages run with full access.** Read-only stages (triage, file fencing, and blind review) stay read-only, while Owner build stages run inside isolated Git worktrees without interactive prompts. Agents can read, edit, and delete files and run commands as your user. Use Autopilot only on repositories and machines where you accept this.

## Start in two steps

1. **Install `/autopilot` with `pdd setup`:**

   ```sh
   pdd setup
   ```

2. **Invoke `/autopilot` inside your coding agent** (or `$autopilot` in Codex) in any repository:

   ```text
   /autopilot
   ```

Run `pdd autopilot` in your terminal anytime for a quick offline setup guide, or `pdd metrics --window 24h` for your live PR scorecard. `/autopilot` needs only `git`, `gh`, and your coding agent (plus **Node.js >= 22.16.0** when PDD repositories run hosted `pdd test` / `pdd run` / `pdd mcp` or Client JIT).

## Runners: Native Subagents + Herdr Mission-Control

Autopilot works out of the box with zero extra daemons or wrappers, and automatically upgrades when `herdr` is installed:

| Runner | When it runs | Best for |
|---|---|---|
| **Native subagents** *(default)* | Zero extra setup — works Day-0 inside Antigravity, Claude Code, Codex, and Gemini | Getting started immediately in your existing coding agent |
| **Herdr Mission-Control** *(auto-upgrade)* | Automatically enabled when `herdr` is installed on `PATH` (or `runner: herdr` in `~/.config/pdd-autopilot/profile.md`) | Watching parallel workers live in named workspaces/panes, mixing CLI families (`pdd agy`, `pdd codex`, `pdd claude`), isolating crashes, and jumping in to steer any worker directly |

Install Herdr Mission-Control optionally in one command:

```sh
pdd install herdr
```

In Herdr Mission-Control mode, each Owner runs in its own named Herdr workspace/pane (`herdr workspace create` / `herdr pane run`) inside `../wt-<repo>-issue-<N>`, each cross-family blind Reviewer runs in its own Herdr pane (or `exec` subprocess) with a different model family, and the Lead monitors completion via `herdr workspace list` (`agent_status: done|working`) and `herdr pane read <pane>`.

## Continuous autonomous loop

To keep Autopilot working continuously across batches without waiting at a chat prompt after a wave finishes, register your coding agent's native recurring schedule (for example, `/schedule` or a 15-minute cron wakeup, or a wakeup on PR merge). Each wakeup re-enters Step 0: runs `git fetch origin <base>`, refreshes open PR fences, cleans up merged worktrees, and dispatches newly unblocked lanes automatically.

## What Autopilot does with each issue

```text
Open Issue ─▶ Triage & Fence (read-only) ─▶ Owner Build (isolated worktree)
                                                    │
                                                    ▼
          PR & Live Proof ◀─ Blind Review Swarm ◀─ Deliberate-Break Probe
```

The `/autopilot` skill routes work across three consolidated playbooks (`skills/autopilot/playbooks/`):

1. **`triage-and-pick`**: Classifies open issues read-only using `.pdd/autopilot/triage.md`, skips issues with open PRs, detects regressions, fences expected files, and builds disjoint parallel lanes (`units.tsv`).
2. **`build-and-ship`**: Assigns 1 Owner per unit in `../wt-<repo>-issue-<N>` on `pdd/issue-<N>-<slug>`, runs Prompt Space before Code Space on PDD repos, captures real BEFORE → AFTER live proof and a Deliberate-Break Probe, opens one PR, babysits CI, and ships safely.
3. **`review-and-retro`**: Runs a 3-lane base-pinned review swarm at the exact `<head_sha>` (deterministic checks, independent live proof + break probe, and cross-family blind audit against `REVIEW.md`), reports `pdd metrics`, logs retro lessons, and cleans finished worktrees.

## Two modes: `observe` vs `auto`

| Mode | What happens to the pull request | How to turn it on |
|---|---|---|
| **`observe`** *(default)* | Autopilot opens a verified, reviewed PR. **You merge.** | Default on every repo. Start here. |
| **`auto`** | Autopilot merges (or enqueues) after all gates and CI pass on the exact `<head_sha>`. | Set `mode: auto` in BOTH trusted `WORKFLOW.md` on `origin/<base>` and `~/.config/pdd-autopilot/profile.md`, and configure a reviewer from a different model family than the builder (for example, Claude reviews Codex). |

**Guardrails that stay on even in `auto` mode:**

- **Protected files always hold for a person:** Changes to `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/**`, `.github/workflows/**`, or your custom `protected_paths` never auto-merge.
- **Cross-family review required:** A `same-family` review verdict never auto-merges.
- **Trusted config only:** Autopilot reads `WORKFLOW.md`, `REVIEW.md`, and `.pdd/autopilot/triage.md` strictly from `git show origin/<base>:<path>` — never from a PR or working tree.

## Repository settings (`WORKFLOW.md`)

Autopilot works without any config file. To customize settings for a repository, copy the starter templates from [`skills/autopilot/templates/`](../skills/autopilot/templates/), commit them, and merge into your base branch.

| Setting | What it controls | Default |
|---|---|---|
| `mode` | `observe` (human merges) or `auto` | `observe` |
| `code_space` | How far PDD repos go past prompts in one PR: `on_demand`, `auto`, or `always` | `on_demand` |
| `max_concurrent` | Parallel worker cap: `auto` (up to 16, bounded by disjoint file lanes and host RAM/CPU/disk headroom) or integer `1–16` | `auto` |
| `base` | Target branch for pull requests | `main` |
| `label` | Priority GitHub label | `pdd:autopilot` |
| `max_repair_rounds` | Repair rounds between reviews (2 = at most 3 review rounds) | `2` |
| `metrics` | `pdd metrics` defaults: `timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope` | Local timezone, `00:00`, 7 days |
| `trusted_users` | Extra GitHub logins whose comments Autopilot reads | Owner and write collaborators |
| `protected_paths` | File globs that always require human merge | `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/**`, `.github/workflows/**` |

### `code_space` behavior on PDD repositories

| Value | What happens |
|---|---|
| `on_demand` *(default)* | Pure code bugs and plain repos go straight to code. Features and prompt changes open a Prompt-Space-only PR (`Refs #<N>`) with a live Prompt Interpreter preview and pause until a person approves Code Space. |
| `auto` | Opt-in via trusted `WORKFLOW.md`: settled bugs and features change prompts and Stories first, prove them with `pdd lint` and `pdd test`, then implement code in the same PR. New product surfaces or breaking contracts still stop after the prompt change for a person. |
| `always` | Opt-in via trusted `WORKFLOW.md`: completes Prompt Space → Code Space in one PR unless blocked by a real product or security fork. |

## Measure outcomes (`pdd metrics`)

Track PR merge rate, first-pass review rate, regressions, and run outcomes across daily or weekly windows:

```sh
pdd metrics --window 24h
pdd metrics --window 7d
pdd metrics --tz America/Los_Angeles --day-start 09:00 --days 4 --markdown
```

`pdd metrics` reads its defaults from the `metrics:` block in `origin/<base>:WORKFLOW.md` (`timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope`). CLI flags override the file.

## More detail

- [Autopilot commands](cli.md#autopilot-on-this-machine) — `pdd autopilot` and `pdd metrics` flags.
- [Full `WORKFLOW.md` schema & trust rules](cli-internals.md#workflow-configuration-workflowmd-and-playbooks) — Configuration and trust boundaries.
- [Troubleshooting](TROUBLESHOOTING.md) — Fix common setup or sign-in errors.
