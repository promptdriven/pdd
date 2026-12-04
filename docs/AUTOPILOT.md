# Autopilot

Autopilot works on your GitHub issues without a chat. For each issue, it builds the fix in a separate Git worktree, tests it, break-tests it, reviews it, and opens one pull request — then waits for you to merge.

> [!WARNING]
> **Autopilot write stages run with full access.** Read-only stages (triage, clustering, review, and investigation) run sandboxed, while write stages run your coding agent without interactive prompts inside an isolated Git worktree. Agents can read, change, and delete files and run commands as your user. Use Autopilot only on repositories and machines where you accept this.

**Have 2 minutes?** Start with the two read-only preview commands in step 1. They change no files and write nothing to GitHub.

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

For the native local build, run `pdd autopilot tick --issue N --no-pr`. It investigates the issue, records proposed GitHub actions in the run bundle, and leaves local topic branches. Use `--dry-run` to preview triage. The local build stops at the verification handoff.

| `WORKFLOW.md` setting | Local build behavior |
| --- | --- |
| `appears_twice_action` | `ask_human` asks a trusted person to choose a redesign or patch after a second occurrence. `auto_pr` builds the redesign locally. |
| `prompt_space_handoff` | `auto-continue` continues to Code Space after the prompt checks. `wait-for-go` saves the Prompt Space branch for explicit approval. |
| `pr_style` | `2-pr` stacks a Code Space branch on the Prompt Space branch. `1-pr` puts both commits on one branch. |
| `closed_history_days` | Investigation window for closed issues and merged pull requests. Defaults to 120 days. |

In wait-for-go mode, use `pdd autopilot go` for all waiting builds or `pdd autopilot go N` for one issue. During a local tick, a trusted collaborator can also continue a build by commenting `/autopilot go` on the open prompt PR for the pending commit. Code Space resumes from that verified commit.

Investigation uses full read-only access by default. For an issue from a stranger on a public repository it works within the repository and its investigation handoff.

| Setting | What it controls | Default |
|---|---|---|
| `mode` | `observe` (human merges) or `auto` | `observe` |
| `base` | Target branch for pull requests | `main` |
| `label` | Priority GitHub label | `pdd:autopilot` |
| `max_concurrent` | Max issues running at once | `2` |
| `max_cost_usd` | Stage cost cap in US dollars | `15` |
| `trusted_users` | Extra GitHub logins whose comments Autopilot reads | Owner and write collaborators |
| `providers` | Builder and reviewer agents | `agy` builds |
| `protected_paths` | Extra file globs that always require human merge | Built-in policy list |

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
