# Autopilot

Autopilot turns open GitHub issues into verified, reviewed pull requests inside isolated Git worktrees. For each issue, it loads the repository Product Brain from `origin/<base>`, challenges the UX/API before editing code, reproduces the failure live BEFORE fixing, proves the fix AFTER on the real surface, runs a separate cross-family blind reviewer, enforces three stateless offline safety gates, and surfaces a 5-minute Founder Inbox — then waits for you to merge (or merges automatically in `mode: auto`).

> [!WARNING]
> **Autopilot write stages run with full access.** Read-only stages (triage, pre-code challenge, and blind review) stay read-only, while Owner build stages run inside isolated Git worktrees without interactive prompts. Agents can read, edit, and delete files and run commands as your user. Use Autopilot only on repositories and machines where you accept this.

## Start in two steps

1. **Install `/autopilot` with `pdd setup`:**

   ```sh
   pdd setup
   ```

2. **Invoke `/autopilot` inside your coding agent** (or `$autopilot` in Codex) in any repository:

   ```text
   /autopilot
   ```

Run `pdd autopilot` in your terminal anytime for an offline guide and safety-gate summary, or `pdd metrics --window 24h` for your live PR scorecard. `/autopilot` needs only `git`, `gh`, and your coding agent (plus **Node.js >= 22.16.0** when PDD repositories run hosted `pdd test` / `pdd run` / `pdd mcp` or Client JIT).

## Runners: Headless Subagents + Optional Isolated Herdr Cockpit

Autopilot runs cleanly headless by default with zero heavy daemons or bundled multiplexers:

| Runner | When it runs | Best for |
|---|---|---|
| **Native subagents / `exec`** *(default)* | Zero extra setup — works Day-0 inside Antigravity, Claude Code, Codex, and Gemini using structured JSON exit receipts (`pdd.autopilot.receipt.v1`) | Fast, reliable unattended runs with zero TUI polling |
| **Isolated Herdr cockpit** *(`--cockpit` or `runner: herdr`)* | Optional via `pdd install herdr`; runs strictly inside `--session pdd-autopilot-<repo>` with `--no-focus` so it never hijacks your active terminal | Watching parallel workers live, mixing CLI families (`pdd agy`, `pdd codex`, `pdd claude`), and steering directly |

Install the optional Herdr cockpit in one command:

```sh
pdd install herdr
```

In Herdr cockpit mode, Autopilot creates isolated worktrees with `herdr --session pdd-autopilot-<repo> worktree create --no-focus`, dispatches prompts with `herdr --session pdd-autopilot-<repo> agent prompt`, inspects or waits with `herdr --session pdd-autopilot-<repo> agent list` / `agent get` / `agent wait`, and verifies completion from the worker's structured JSON exit receipt on disk rather than TUI idle heuristics.

## Product Brain & 5-Minute Founder Inbox

Autopilot loads your repository's living Product Brain strictly from `origin/<base>` (`git show origin/<base>:<path>`):

- `product/plan.md` (fallback `ARCHITECTURE.md` / `README.md`) — architecture and boundaries.
- `.pdd/autopilot/triage.md` — repository routing rules (`ready`, `needs-person`, `duplicate`, `cross-repo`, `out-of-scope`).
- `.pdd/autopilot/decisions.md` — product taste, surface budget, verification bar, and non-goals.

All human decisions roll into `$STATE/inbox.md` and `$STATE/inbox.jsonl` as crisp `<= 10`-line cards in **4 types only**:

- **`[DESIGN]`** — Pre-code UX/API fork or cleaner folded alternative vs. `decisions.md`.
- **`[SMELL]`** — Non-blocking alert when repeat regressions or a bug burst share one underlying root cause (*"Pause & redesign, or keep fixing?"*).
- **`[SHIP]`** — Proved, reviewed PR ready for human merge in `mode: observe`.
- **`[ESCALATE]`** — Real credentials, protected paths, or production actions needing a person.

Whenever a human closes, rejects, or redirects an Autopilot PR, the `review-and-retro` playbook proposes pushing the lesson down the trust pyramid: permanent lint/test guard first, then a 1-line rule in `.pdd/autopilot/decisions.md`, then a playbook update.

## Three stateless offline safety gates

Autopilot enforces policy, proof, and shipping through three deterministic offline CLI gates (`0` AI calls, `0` network calls, `--json` capable):

```sh
pdd autopilot check-policy [--base origin/main] [--diff-ref HEAD] [--json]
pdd autopilot verify-receipt --receipt <path> [--head-sha <sha>] [--json]
pdd autopilot ship-check --receipt <path> [--base origin/main] [--diff-ref HEAD] [--head-sha <sha>] [--ci-green] [--json]
```

1. **`pdd autopilot check-policy`:** Reads `WORKFLOW.md`, `.pdd/autopilot/triage.md`, and `.pdd/autopilot/decisions.md` strictly from `--base` (never from the working tree or PR branch), validates schema consistency, and fails closed if `git diff --name-only <base>...<diff-ref>` edits any protected path (always protecting `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/**`, and `.github/workflows/**`).
2. **`pdd autopilot verify-receipt`:** Verifies a `pdd.autopilot.receipt.v1` JSON receipt tied to the exact `<head_sha>`: `repro_before`, passing real-surface `live_after` commands (refusing mocked-only proof), and a separate cross-family blind `SHIP` review with `0` P0 and `0` P1 findings (`reviewer_session != builder_session` and `reviewer_family != builder_family`).
3. **`pdd autopilot ship-check`:** Combines `check-policy`, `verify-receipt`, `--ci-green`, and base-branch `mode`:
   - In **`mode: observe`**: always refuses auto-merge (`observe_mode_inbox_only`, exit `1`) and prints a `[SHIP]` Founder Inbox card.
   - In **`mode: auto`**: exits `0` (`ship_approved`) only when policy, exact-SHA receipt, and `--ci-green` all pass.

## Continuous rolling flow

Autopilot launches ready work continuously in isolated Git worktrees without artificial batch caps, rebases and re-tests automatically if two PRs touch the same file, and lets `pdd accounts` manage provider quota silently. Register your coding agent's native recurring schedule (`/schedule` or a 15-minute cron wakeup) to re-enter Step 0, reclaim merged worktrees, and dispatch unblocked issues automatically.

## Two modes: `observe` vs `auto`

| Mode | What happens to the pull request | How to turn it on |
|---|---|---|
| **`observe`** *(default)* | Autopilot opens a verified, reviewed PR and posts a `[SHIP]` inbox card. **You merge.** | Default on every repo. Start here. |
| **`auto`** | Autopilot merges (or enqueues) only when BOTH trusted `origin/<base>:WORKFLOW.md` and your personal profile set `mode: auto`, the issue is not operator-marked, and `pdd autopilot ship-check --ci-green` exits `0` on `<head_sha>` (exit `0` is necessary, not sufficient alone). | Set `mode: auto` in BOTH trusted `WORKFLOW.md` on `origin/<base>` and `~/.config/pdd-autopilot/profile.md`, and configure a reviewer from a different model family than the builder. |

**Guardrails that stay on even in `auto` mode:**

- **Protected files always hold for a person:** Changes to `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/**`, `.github/workflows/**`, or custom `protected_paths` fail `pdd autopilot check-policy` and never auto-merge.
- **Cross-family independent review required:** A `same-family` or self-approved review fails `pdd autopilot verify-receipt` and never auto-merges.
- **Trusted config only:** `/autopilot` reads `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, and `.pdd/autopilot/decisions.md` strictly from `git show origin/<base>:<path>`, and `pdd autopilot check-policy` reads `WORKFLOW.md`, `.pdd/autopilot/triage.md`, and `.pdd/autopilot/decisions.md` strictly from `--base` (while always protecting `REVIEW.md`) — never from a PR or working tree.

## Repository settings (`WORKFLOW.md`)

Autopilot works without any config file. To customize settings for a repository, copy the starter templates from [`skills/autopilot/templates/`](../skills/autopilot/templates/), commit them (along with optional `.pdd/autopilot/triage.md` and `.pdd/autopilot/decisions.md`), and merge into your base branch.

| Setting | What it controls | Default |
|---|---|---|
| `mode` | `observe` (human merges) or `auto` | `observe` |
| `code_space` | How far PDD repos go past prompts in one PR: `on_demand`, `auto`, or `always` | `on_demand` |
| `max_concurrent` | `auto` (continuous rolling flow bounded by host RAM/CPU/disk headroom, with no artificial batch cap) or an explicit integer `1–16` | `auto` |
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

`pdd metrics` reads its defaults from the `metrics:` block in `origin/<base>:WORKFLOW.md`. CLI flags override the file.

## More detail

- [Autopilot commands](cli.md#autopilot-on-this-machine) — `pdd autopilot` safety gates and `pdd metrics` flags.
- [Full `WORKFLOW.md` schema & trust rules](cli-internals.md#workflow-configuration-workflowmd-and-playbooks) — Configuration and trust boundaries.
- [Troubleshooting](TROUBLESHOOTING.md) — Fix common setup or sign-in errors.
