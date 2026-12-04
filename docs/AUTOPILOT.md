# Autopilot

Autopilot works on your GitHub issues without a chat. For each issue, it builds the fix in a separate Git worktree, tests it, break-tests it, reviews it, and opens one pull request — then waits for you to merge.

> [!WARNING]
> **Autopilot write stages run with full access.** Read-only stages (triage, clustering, review, and investigation) run sandboxed, while write stages run your coding agent without interactive prompts inside an isolated Git worktree. Agents can read, change, and delete files and run commands as your user. Use Autopilot only on repositories and machines where you accept this.

**Have 2 minutes?** Start with the two read-only preview commands in step 1. They change no files and write nothing to GitHub.

## Before you start

- `pdd` is installed and set up ([Install](USAGE.md#1-install)). Autopilot requires **Node.js 22.20** or newer.
- You are inside a Git clone of a GitHub repository where you have write access.
- `gh auth login` is done.
- Sign in to Antigravity (`agy`), Claude Code (`claude`), Codex (`codex login`), or Gemini (`gemini`). Run `pdd autopilot setup` on the native CLI and choose Personal computer or Dedicated server. Setup shows the available plain commands and PDD account-pool wrappers grouped by AI kind. Run `pdd autopilot doctor` to check readiness.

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

The native setup uses your selected AI for all jobs. Use `pdd autopilot config` to pick a different AI for review or change the model and effort for each job.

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

- **Protected files always hold for a person:** Changes to `WORKFLOW.md`, `.pdd/autopilot/**`, `pdd.json`, `package.json`, `.github/workflows/**`, or `CODEOWNERS` never auto-merge.
- **Required GitHub reviews stay with a person.**
- **Post-merge circuit breaker:** If base-branch CI fails after a merge, an Autopilot PR is reverted, or closed issues reopen, Autopilot drops back to `observe` mode automatically. Inspect and clear it once fixed:

```sh
pdd autopilot investigate
pdd autopilot stop --clear-breaker
```

## Change settings

Run `pdd autopilot config` to change settings for this computer. It controls AI, model and effort per job, concurrent issues, the polling interval, resource headroom, quick or full tests and the daily limit. Choose **Settings for this repo** to edit mode, Prompt Space handoff, PR style, the open PR limit, the repeated-problem action and the number of review rounds. The menu saves repository settings to a local `WORKFLOW.md`. Merge the file to your base branch to apply them.

Autopilot reads `WORKFLOW.md` and `.pdd/autopilot/*.md` **only from your base branch on GitHub (`origin/<base>`)** — never from an open pull request or uncommitted files.

| Setting | What it controls | Default |
|---|---|---|
| `mode` | `observe` (human merges) or `auto` | `observe` |
| `base` | Target branch for pull requests | `main` |
| `label` | Priority GitHub label | `pdd:autopilot` |
| `max_concurrent` | Max issues running at once | `2` |
| `max_cost_usd` | Stage cost cap in US dollars | `15` |
| `trusted_users` | Extra GitHub logins whose comments Autopilot reads | Owner and write collaborators |
| `providers` | Builder and reviewer agents | `agy` builds |

<details>
<summary>Metrics, custom playbooks, and cleanup</summary>

Check PR merge rate, regressions, and run outcomes:

```sh
pdd metrics --window 7d
```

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
- [All `WORKFLOW.md` settings and playbooks](cli-internals.md#workflow-configuration-workflowmd-and-playbooks) — Full schema and trust rules.
- [Tick pipeline and worktrees](cli-internals.md#tick-pipeline-worktrees-and-trust-boundaries) — Stage-by-stage details.
- [Troubleshooting](TROUBLESHOOTING.md) — Fix common setup or sign-in errors.
