# Autopilot

Autopilot works on your GitHub issues end to end. For each issue, it builds the fix in an isolated Git worktree, tests it, break-tests it, runs a blind read-only review, and opens one pull request — then waits for you to merge by default.

> [!WARNING]
> **Autopilot write stages run with full access.** Read-only stages (triage, clustering, review, and investigation) run sandboxed, while write stages run your coding agent without interactive prompts inside an isolated Git worktree. Agents can read, change, and delete files and run commands as your user. Use Autopilot only on repositories and machines where you accept this.

**Have 2 minutes?** Start with the two read-only preview commands in step 1. They change no files and write nothing to GitHub.

## Two ways to run Autopilot

| Way | Start it with | Best for |
|---|---|---|
| **`/autopilot` skill** | `/autopilot` in Claude Code, Antigravity, or Gemini CLI, or `$autopilot` in Codex | Driving issues from the agent you already use, across one or many PDD or plain repositories |
| **`pdd autopilot` command** | `pdd autopilot tick` or `pdd autopilot start` (native Rust `crates/pdd-autopilot`) | Unattended daemon or bounded tick runs on one repository |

`pdd setup` installs the `/autopilot` skill next to `/pdd`. The skill needs only `git`, `gh`, and a coding agent; it uses `pdd`, `jq`, and a terminal multiplexer when present.

The skill routes work across three playbooks (`triage-and-pick`, `build-and-ship`, and `review-and-retro`, plus starter `WORKFLOW.md` and `REVIEW.md` templates in `skills/autopilot/templates/`). Each pull request gets one owner, one worktree off `origin/<base>`, and one branch named `pdd/issue-<N>-<slug>`. The Lead verifies the exact head commit with three independent lanes: deterministic gates, BEFORE and AFTER live proof on the real user surface, and a blind audit loading `REVIEW.md` from `origin/<base>`.

Both `/autopilot` and `pdd autopilot` read trusted configuration strictly from `origin/<base>` — never from a pull request or the working tree:

| File | Read by | Holds |
|---|---|---|
| `WORKFLOW.md` | Skill and `pdd autopilot` | `mode`, `code_space`, `protected_paths`, `metrics:`, `resources:`, `providers:`, and optional skill-only `live_proof_cmd` / `live_proof_repos` |
| `REVIEW.md` | Skill | The blind review contract for this repository |
| `.pdd/autopilot/triage.md` | Skill | Repository-specific rules for issue classification |
| `.pdd/autopilot/<PLAYBOOK>.md` | `pdd autopilot` | Ejected stage playbooks overriding the 9 bundled Rust playbooks in `crates/pdd-autopilot/assets/playbooks/` |

`code_space` controls how far a PDD repository goes past Prompt Space in one pull request:

| Value | What happens |
|---|---|
| `auto` *(default)* | A pure code bug goes straight to Code Space. A settled bug or feature updates prompts, `.prompt.svg` cards, and Stories first, proves them with `pdd lint` and `pdd test`, then builds Code Space in the same PR. A new product surface or breaking contract stops in Prompt Space for a person. |
| `on_demand` | Stops in Prompt Space with a live preview until a person approves moving into Code Space. |
| `always` | Goes from Prompt Space to Code Space in one PR unless blocked by a real product or security fork. |

Every Autopilot PR body carries `- **Prompt Space:**`, `- **Break-It:**`, `- **Live Proof:**`, `- **Blind Review:**`, and `- **Not proved:**` lines, so `pdd metrics` tracks outcomes even without a local ledger.

## Before you start

- `pdd` is installed and set up ([Install](USAGE.md#1-install)). `pdd autopilot` runs natively in the compiled Rust binary (`crates/pdd-autopilot`). **Node.js >= 22.16.0** is required when runs invoke hosted Prompt Interpreter commands (`pdd test`, `pdd run`, `pdd mcp`) or Client JIT via `@promptdriven/runtime-client`.
- You are inside a Git clone of a GitHub repository where you have write access.
- `gh auth login` is done.
- One coding agent is installed and signed in: **Antigravity (`agy`)**, **Claude Code (`claude`)**, **Codex (`codex`)**, or **Gemini CLI (`gemini`)**.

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

The default builder agent is Antigravity (`agy`). Pass `--provider claude`, `--provider codex`, or `--provider gemini` to `tick` or `start` to use another agent.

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
4. **Verify, break-test, and review:** Runs `pdd lint --diff`, your repo's tests, and `pdd prove` (when configured). Then a fresh clean-context agent tries to break the fix, and a separate read-only reviewer inspects the diff.
5. **Open PR:** Opens one pull request and keeps a single `PDD Autopilot Workpad` comment updated on the issue.

## Two modes: `observe` vs `auto`

| Mode | What happens to the pull request | How to turn it on |
|---|---|---|
| **`observe`** *(default)* | Autopilot opens a verified, reviewed PR. **You merge.** | Default on every repo. Start here. |
| **`auto`** | Autopilot merges (or enqueues) after all gates and CI pass on the exact commit. | Set `mode: auto` in `WORKFLOW.md` on your base branch and configure a reviewer from a different model family than the builder (for example, Claude reviews Codex). |

**Guardrails that stay on even in `auto` mode:**

- **Protected files always hold for a person:** Changes to `WORKFLOW.md`, `.pdd/autopilot/**`, `pdd.json`, `package.json`, `Cargo.toml`, `.github/workflows/**`, `CODEOWNERS`, or your custom `protected_paths` never auto-merge.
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
| `code_space` | Prompt-Space vs Code-Space gate: `auto`, `on_demand`, or `always` | `auto` |
| `base` | Target branch for pull requests | `main` |
| `label` | Priority GitHub label | `pdd:autopilot` |
| `max_concurrent` | Max issues running at once (1–16; `/autopilot` skill also accepts `auto`) | `2` |
| `max_cost_usd` | Stage cost cap in US dollars | `15` |
| `trusted_users` | Extra GitHub logins whose comments Autopilot reads | Owner and write collaborators |
| `providers` | Builder and reviewer agents (`agy`, `codex`, `claude`, `gemini`) | `agy` builds |
| `resources` | Machine headroom guards (`profile`, `max_parallel`, `min_free_ram_gb`, `min_free_disk_gb`, `max_cpu_load`) | `laptop` defaults |
| `protected_paths` | Extra file globs that always require human merge | Built-in immutable policy list |
| `metrics` | `pdd metrics` defaults: `timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope` | Local timezone, `00:00`, 7 days |

<details>
<summary>Metrics, custom playbooks, and cleanup</summary>

Check PR merge rate, regressions, and run outcomes:

```sh
pdd metrics --window 7d
pdd metrics --tz America/Los_Angeles --day-start 09:00 --days 4 --markdown
```

`pdd metrics` takes its defaults from the `metrics:` block in `WORKFLOW.md` (`timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope`). Flags win over the file.

Eject and customize any stage playbook (`SOLVE.md`, `BREAK-IT.md`, `REVIEW.md`, `LAND.md`, and others) into `.pdd/autopilot/`:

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
