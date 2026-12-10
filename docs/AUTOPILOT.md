# Autopilot

Autopilot works on your GitHub issues without a chat. For each issue, it builds the fix in a separate Git worktree, tests it, break-tests it, reviews it, and opens one pull request — then waits for you to merge.

> [!WARNING]
> **Autopilot write stages run with full access.** Read-only stages (triage, clustering, review, and investigation) run sandboxed, while write stages run your coding agent without interactive prompts inside an isolated Git worktree. Agents can read, change, and delete files and run commands as your user. Use Autopilot only on repositories and machines where you accept this.

**Have 2 minutes?** Start with the two read-only preview commands in step 1. They change no files and write nothing to GitHub.

## Two ways to run Autopilot

| Way | Start it with | Best for |
|---|---|---|
| **`pdd-autopilot` skill** | `/pdd-autopilot` in Claude Code, Gemini, or Antigravity, or `$pdd-autopilot` in Codex | Driving issues from the agent you already use, on PDD and plain repositories, with one or many repositories |
| **`pdd autopilot` command** | `pdd autopilot tick` or `pdd autopilot start` | Unattended runs on one repository (the rest of this page) |

`pdd setup` installs the `pdd-autopilot` skill next to the `pdd` skill. The skill needs only `git`, `gh`, and a coding agent. It uses `pdd`, `jq`, and a terminal multiplexer when they are present.

The skill routes each request to a playbook: `setup` → `triage` / `triage-eval` → `pick` → `autopilot-full` → `orchestrate` → `review-swarm`, `babysit`, `shipping`, `metrics`, `worktree-cleanup`, and `retro`. Each pull request gets one owner, one worktree off `origin/<base>`, and one branch named `pdd/issue-<N>-<slug>`. The Lead verifies it at the exact head commit with three independent lanes: deterministic gates, a BEFORE and AFTER live proof on the real user surface, and a blind audit that loads `REVIEW.md` from the base commit.

Both ways read their trusted files from `origin/<base>` only, never from a pull request or the working tree:

| File | Read by | Holds |
|---|---|---|
| `WORKFLOW.md` | Skill and command | `mode`, `protected_paths`, and `metrics:` defaults, plus `code_space`, `live_proof_cmd`, and `live_proof_repos` for the skill only |
| `REVIEW.md` | Skill | The blind review contract for this repository |
| `.pdd/autopilot/triage.md` | Skill | Repository rules for the issue classifier |
| `.pdd/autopilot/<PLAYBOOK>.md` | Command | Ejected stage playbooks such as `REVIEW.md` and `ISSUE-CLASSIFIER.md` |

`code_space` decides how far a PDD repository goes past the prompts in one pull request:

| Value | What happens |
|---|---|
| `auto` *(default)* | A pure code bug goes straight to code. A settled bug or feature changes prompts and Stories first, proves them with `pdd lint` and `pdd test`, then changes code in the same PR. A new product surface or a breaking contract stops after the prompt change for a person. |
| `on_demand` | Stops after the prompt change with a live preview, until a person approves the code change. |
| `always` | Goes from prompts to code in one PR every time, and stops only for a real product or security blocker. |

Every Autopilot PR body carries `- **Prompt Space:**`, `- **Break-It:**`, `- **Live Proof:**`, `- **Blind Review:**`, `- **PRD Impact:**`, and `- **Not proved:**` lines, so `pdd metrics` counts it even without a local ledger. The skill's `templates/` folder has starter `WORKFLOW.md`, `REVIEW.md`, and `triage.md` files.

## Before you start

- `pdd` is installed and set up ([Install](USAGE.md#1-install)). Autopilot requires **Node.js 22.20** or newer.
- You are inside a Git clone of a GitHub repository where you have write access.
- `gh auth login` is done.
- One coding agent is installed and signed in: Antigravity (`agy`), Claude Code (`claude`), or Codex (`codex`).

## Start in four steps

**1. Preview first (read-only):**

Group open issues and see a suggested order:

```sh
pdd autopilot cluster
```

Preview how Autopilot classifies one issue:

```sh
pdd autopilot tick --issue 42 --dry-run
```

**2. Run one issue from start to pull request:**

```sh
pdd autopilot tick --issue 42
```

**3. Or run continuously in `observe` mode (opens PRs, never merges):**

```sh
pdd autopilot start
```

**4. Check status or stop anytime:**

```sh
pdd autopilot status
pdd autopilot stop
```

The default builder agent is Antigravity (`agy`). Pass `--provider claude` or `--provider codex` to `tick` or `start` to use another agent.

## What Autopilot does with each issue

```text
Open Issue ─▶ Triage (read-only) ─▶ Solve (isolated worktree)
                                          │
                                          ▼
          PR & Workpad ◀─ Blind Review ◀─ Break-Test ◀─ Verify Gate
```

1. **Select:** Picks the next eligible open issue. Issues labeled `pdd:autopilot` go first, and issues blocked by an open parent issue wait.
2. **Triage (read-only):** Strips comments from untrusted accounts, redacts secrets, and checks if the issue is ready. (`--dry-run` stops here.)
3. **Solve (isolated worktree):** Builds the fix in a separate Git worktree on branch `pdd/issue-<N>`. Your main checkout stays clean.
4. **Verify, break-test, and review:** Runs lint, your repo's tests, and `pdd prove` (when configured). Then a fresh clean-context agent tries to break the fix, and a separate read-only reviewer inspects the diff.
5. **Open PR:** Opens one pull request and keeps a single `PDD Autopilot Workpad` comment updated on the issue.

## Two modes: `observe` vs `auto`

| Mode | What happens to the pull request | How to turn it on |
|---|---|---|
| **`observe`** *(default)* | Autopilot opens a verified, reviewed PR. **You merge.** | Default on every repo. Start here. |
| **`auto`** | Autopilot merges (or enqueues) after all gates and CI pass on the exact commit. | Set `mode: auto` in `WORKFLOW.md` on your base branch and set a reviewer from a different model family than the builder (for example, Claude reviews Codex). |

**Guardrails that stay on even in `auto` mode:**

- **Protected files always hold for a person:** Changes to `WORKFLOW.md`, `.pdd/autopilot/**`, `pdd.json`, `package.json`, `.github/workflows/**`, `CODEOWNERS`, or your custom `protected_paths` never auto-merge.
- **Required GitHub reviews stay with a person.**
- **Post-merge circuit breaker:** If base-branch CI fails after a merge, an Autopilot PR is reverted, or closed issues reopen, Autopilot drops back to `observe` mode automatically. Inspect and clear it once fixed:

```sh
pdd autopilot investigate
pdd autopilot stop --clear-breaker
```

## Change settings (`WORKFLOW.md`)

Autopilot works without any config file. To customize settings, copy the default file into your repository, commit it, and merge it into your base branch:

```sh
pdd autopilot eject WORKFLOW.md
```

Autopilot reads `WORKFLOW.md` and `.pdd/autopilot/*.md` **only from your base branch on GitHub (`origin/<base>`)** — never from an open pull request or uncommitted files.

| Setting | What it controls | Default |
|---|---|---|
| `mode` | `observe` (human merges) or `auto` | `observe` |
| `code_space` | How far the `pdd-autopilot` skill goes past prompts in one PR: `auto`, `on_demand`, or `always`. Only the skill reads it; the headless loader rejects the key, so set it only in repositories that the headless command does not run | `auto` |
| `live_proof_cmd`, `live_proof_repos` | The command that proves a change live on the BEFORE and AFTER trees, and public sample repositories it runs in. Skill only, like `code_space`. Empty means the skill finds the surface from the diff | Empty |
| `metrics` | `pdd metrics` defaults: `timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope` | Local timezone, `00:00`, 7 days |
| `base` | Target branch for pull requests | `main` |
| `label` | Priority GitHub label | `pdd:autopilot` |
| `max_concurrent` | Max issues running at once (1–16). The `pdd-autopilot` skill also accepts `auto` and runs `min(ceiling, lanes, machine budget)` workers | `2` |
| `max_cost_usd` | Stage cost cap in US dollars | `15` |
| `trusted_users` | Extra GitHub logins whose comments Autopilot reads | Owner and write collaborators |
| `providers` | Builder and reviewer agents | `agy` builds |
| `protected_paths` | Extra file globs that always require human merge | Built-in policy list |

<details>
<summary>Metrics, custom playbooks, and cleanup</summary>

Check PR merge rate, regressions, and run outcomes:

```sh
pdd metrics --window 7d
pdd metrics --tz America/Los_Angeles --day-start 09:00 --days 4 --markdown
```

`pdd metrics` takes its defaults from the `metrics:` block in `WORKFLOW.md` (`timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope`). Flags win over the file.

Eject and customize any stage playbook (`SOLVE.md`, `BREAK-IT.md`, `REVIEW.md`, and others) into `.pdd/autopilot/`:

```sh
pdd autopilot eject SOLVE.md
```

Autopilot removes its own worktrees when each run ends. To remove a manual worktree:

```sh
git worktree list
git worktree remove ../path/to/worktree
```

</details>

## More detail

- [Autopilot commands](cli.md#autopilot-on-this-machine) — Every command and flag.
- [All `WORKFLOW.md` settings and playbooks](internal/cli-internals.md#workflow-configuration-workflowmd-and-playbooks) — Full schema and trust rules.
- [Tick pipeline and worktrees](internal/cli-internals.md#tick-pipeline-worktrees-and-trust-boundaries) — Stage-by-stage details.
- [Troubleshooting](TROUBLESHOOTING.md) — Fix common setup or sign-in errors.
