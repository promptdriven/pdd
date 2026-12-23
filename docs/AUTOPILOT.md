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

## Autopilot runners

Autopilot defaults to native subagents and selects Herdr Mission-Control inside a live Herdr session.

| Runner | When it runs | Best for |
|---|---|---|
| **Native subagents / `exec`** | Native subagents are the default when the caller has no live Herdr attachment. Use `--no-herdr` or `runner: subagents` to select them explicitly. Use `runner: exec` for headless execution. Workers write JSON exit records. | Unattended runs without terminal polling |
| **Herdr Mission-Control** | Selected when Herdr is installed and the calling pane belongs to a reachable local Herdr session. Uses that session with `--no-focus`. | Watching parallel workers live, mixing CLI families (`pdd agy`, `pdd codex`, `pdd claude`), and steering directly |

Install Herdr Mission-Control with `pdd install herdr`. Run `pdd autopilot --json` inside a Herdr pane to check `herdr_session_active` and `active_runner`.

```sh
pdd install herdr
```

With Herdr Mission-Control, Autopilot opens isolated Git worktrees with `herdr worktree open --path <worktree> --no-focus`, dispatches prompts with `herdr agent prompt`, and inspects or waits with `herdr agent get` and `herdr agent wait`. The worker's JSON exit record and process exit confirm completion.

## Product Brain, Token-Budgeted Product Plan & 5-Minute Founder Inbox

Autopilot loads your repository's living Product Brain strictly from `origin/<base>` (`git show origin/<base>:<path>`):

- `PRD.md` — primary authority for product direction, principles, and scope (warn above `4,000` tokens, refuse above `5,000`), always outranking noisy or ambiguous issue prose.
- `product/plan.md` (fallback `ARCHITECTURE.md` / `README.md`) — module map, boundaries, and technical architecture bounded by `product_plan_max_tokens` (default `6000` tokens). **New features align with `PRD.md` and `product/plan.md` first → Prompt Space → Code Space.**
- `.pdd/autopilot/triage.md` — repository routing rules supporting canonical `pdd.autopilot.triage.v2` verdicts (`waiting`, `settled`, `cross-repo`, `ready`, `needs-person`).
- Optional repo-specific Prompt-Space specs under `.pdd/autopilot/` — deterministic steps and repository rules promoted from retrospectives so repo owners can inspect, version, and fix their own Autopilot rules directly in Prompt Space.

All human decisions roll into `$STATE/inbox.md` and `$STATE/inbox.jsonl` as crisp `<= 10`-line cards in **4 types only**:

- **`[DECIDE]` / `[DESIGN]`** — True unadaptable conflict or pre-code UX/API fork against `PRD.md` (and `product/plan.md` module boundaries).
- **`[SMELL]`** — Non-blocking alert when repeat regressions, a bug burst sharing one root cause, or recurring miss-triage gaps appear (*"Pause & redesign, or keep fixing?"*).
- **`[SHIP]`** — Proved, reviewed PR ready for human merge in `mode: observe`.
- **`[ESCALATE]`** — Real credentials, protected paths, or production actions needing a person.

### Per-repo Prompt-Space retrospective & daily miss-triage report

- **Per-repo deterministic Prompt-Space specs:** After running Autopilot across a few runs on a repo, `review-and-retro` promotes repeating deterministic steps and triage rules into repo-specific Prompt-Space specs (opened as a human-reviewed PR) so owners can read and adjust their own rules directly in Prompt Space.
- **"Remove the Correction" trust pyramid:** Whenever a human closes, rejects, or redirects an Autopilot PR, `review-and-retro` proposes pushing the lesson down the trust pyramid: permanent lint/test guard first, then a repo-specific Prompt-Space spec or concise high-level rule in `PRD.md` (primary product truth, warn `> 4,000` / refuse `> 5,000` tokens) or `product/plan.md` (module map, within `product_plan_max_tokens`), then a playbook update.
- **Automated daily miss-triage report:** A daily scheduled read-only audit run with a high-reasoning cross-family model produces a morning summary (`$STATE/miss-triage-YYYYMMDD.md`) explaining why skipped or unclaimed open issues were not taken, along with concrete recommendations to improve `PRD.md`, `.pdd/autopilot/triage.md`, repo Prompt-Space specs, or `product/plan.md`.

## Three stateless offline safety gates

Autopilot enforces policy, proof, and shipping through three deterministic offline CLI gates (`0` AI calls, `0` network calls, `--json` capable):

```sh
pdd autopilot check-policy [--base origin/main] [--diff-ref HEAD] [--json]
pdd autopilot verify-receipt --receipt <path> [--head-sha <sha>] [--json]
pdd autopilot ship-check --receipt <path> [--base origin/main] [--diff-ref HEAD] [--head-sha <sha>] [--ci-green] [--json]
```

1. **`pdd autopilot check-policy`:** Reads `PRD.md`, `WORKFLOW.md`, `.pdd/autopilot/triage.md`, and `product/plan.md` strictly from `--base` (never from the working tree), validates schema consistency and enforces `PRD.md` (`> 4,000` warn / `> 5,000` refuse) and `product_plan_max_tokens` budgets (checking the modified `--diff-ref` copy when changed, otherwise the `--base` copy), and fails closed when any protected path changes, including a deletion or either side of a rename.
2. **`pdd autopilot verify-receipt`:** Verifies a `pdd.autopilot.receipt.v1` or `pdd.autopilot.receipt.v2` JSON receipt tied to the exact `<head_sha>`: `repro_before`, passing real-surface `live_after` commands (refusing mocked-only proof), v2 Prompt Space ancestor and Full-Flow Live Coverage Audit (`missed_places: 0`, `full_flow_live: true`), and a separate cross-family blind `SHIP` review with `0` P0 and `0` P1 findings (`reviewer_session != builder_session` and `reviewer_family != builder_family`).
3. **`pdd autopilot ship-check`:** Combines `check-policy`, `verify-receipt`, `--ci-green`, and the effective mode from both the base and the operator profile.
   - In **`mode: observe`**, passing policy and receipt checks return `observe_mode_inbox_only` (exit `1`) with a `[SHIP]` Founder Inbox card.
   - In **`mode: auto`**: exits `0` (`ship_approved`) only when policy, exact-SHA receipt, and `--ci-green` all pass.

## Stage gates

For prompt and behavior changes, `code_space: on_demand` waits for a person's approval after Prompt Space checks. Trusted `code_space: auto` allows settled work to proceed after those checks and any approval required by the repository. Pure code bugs with an unchanged contract follow the repository's bug workflow. The owner reproduces the issue on the base, proves the fix on the real surface, runs the deliberate-break probe, and obtains an independent cross-family review with zero P0 or P1 findings.

For a feature that needs a product or UX decision, Stage 1 opens a one-page Prompt Space PR with `Refs #<N>` and two or three bold decision questions at the top. Autopilot pauses before code after `pdd draw`, `pdd lint`, and hosted `pdd test` pass. The repository owner can approve that exact revision in a GitHub review or reply `approve <full-head-sha>`. A request for edits sends the PR back through Prompt Space checks. A scheduled coordinator wakeup checks the owner's GitHub identity and current PR head, then starts Stage 2 on the same branch and PR after approval. A new commit invalidates the approval. Stage 2 runs the real proof, break probe, and independent blind review.

## Worktree reclaim and worker launches

Autopilot removes each retired worktree as soon as its push is confirmed. It keeps the branch and can recreate the checkout from `origin/<branch>` for a repair. Git must show an empty porcelain status and the checked-out commit must match `origin/<branch>`. Ignored build artifacts go with the checkout.

Before every worker launch, Autopilot retries eligible removals, then checks the destination's disk. It pauses launches only for the disk emergency when available space is `2 GB` or less. A busy host reduces concurrency. Run `pdd autopilot preflight --worktree-dir PATH --dry-run --json` to read the disk and load results without removing worktrees.

An optional `env:` block in trusted `WORKFLOW.md` provides literal environment values to workers. This works with any build tool or cache. Use the block for non-secret values.

## Two modes: `observe` vs `auto`

`PDD_AUTOPILOT_PROFILE` selects the operator profile, with relative paths resolved from the invocation directory. The default is `~/.config/pdd-autopilot/profile.md`. Set `reviewer_cli` to an executable name such as `claude` or `pdd-claude`, or use `none`. Use an absolute `state_root` path or start it with `~/`. Run `pdd autopilot --json` to see these resolved settings. Set `PDD_AUTOPILOT_LOCAL_ONLY=1` to keep proposals, proof, and Founder Inbox cards local.

| Mode | What happens to the pull request | How to turn it on |
|---|---|---|
| **`observe`** *(default)* | Autopilot opens a verified, reviewed PR and posts a `[SHIP]` inbox card. **You merge.** | Default on every repo. Start here. |
| **`auto`** | Autopilot merges (or enqueues) only when BOTH trusted `origin/<base>:WORKFLOW.md` and your personal profile set `mode: auto`, the issue is not operator-marked, and `pdd autopilot ship-check --ci-green` exits `0` on `<head_sha>` (exit `0` is necessary, not sufficient alone). | Set `mode: auto` in BOTH trusted `WORKFLOW.md` on `origin/<base>` and `~/.config/pdd-autopilot/profile.md`, and configure a reviewer from a different model family than the builder. |

**Guardrails that stay on even in `auto` mode:**

- **Protected files always hold for a person:** Changes to security, authentication, cryptography, billing, money, Stripe, database migrations, Terraform, production AWS infrastructure, workflow and policy paths, or custom `protected_paths` fail `ship-check` for both automated merge and deployment. For example, this covers `src/auth/session.js`, `db/migrations/001.sql`, and `infra/network.tf` even with an empty custom list.
- Built-in protections also include Terraform JSON files, files with names beginning with `AGENTS.md`, `CLAUDE.md`, `CODEOWNERS`, `Jenkinsfile`, `.gitlab-ci.yml`, or `.gitlab-ci.yaml`, and the contents of `.circleci/` and `.buildkite/`. These rules ignore case and apply anywhere in the repository.
- **Cross-family independent review required:** A `same-family` or self-approved review fails `pdd autopilot verify-receipt` and never auto-merges.
- **Trusted config only:** `/autopilot` reads `PRD.md`, `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, and `product/plan.md` strictly from `git show origin/<base>:<path>`, and `pdd autopilot check-policy` reads `PRD.md`, `WORKFLOW.md`, `.pdd/autopilot/triage.md`, and base `product/plan.md` strictly from `--base` (enforcing `PRD.md` and `product_plan_max_tokens` budgets on the modified `--diff-ref` copy when changed, else the `--base` copy, while always protecting `PRD.md`, `WORKFLOW.md`, and `REVIEW.md`) — never from the working tree.

## Repository settings (`WORKFLOW.md`)

Autopilot works without any config file. To customize settings for a repository, copy the starter templates from [`skills/autopilot/templates/`](../skills/autopilot/templates/) (`PRD.md`, `WORKFLOW.md`, `REVIEW.md`), commit them (along with optional `.pdd/autopilot/triage.md` and `product/plan.md`), and merge into your base branch.

| Setting | What it controls | Default |
|---|---|---|
| `mode` | `observe` (human merges) or `auto` | `observe` |
| `code_space` | `on_demand` stops after Stage 1 Prompt Space for human approval. `auto` advances proved, `ready` units to Code Space after Prompt Space lint and hosted tests pass (enforced by Receipt v2). | `on_demand` |
| `draft_pr_only` | When `true`, builds open Draft PRs only and `ship-check` refuses auto-merge. | `false` |
| `max_turns` / `max_cost_usd` | Per-worker turn and USD budget limits enforced for Claude workers (all workers enforce `timeout_minutes`). | `40` / `15` |
| `env` | Literal environment values inherited by worker commands. The operator reserves `PDD_AUTOPILOT_PROFILE` and `PDD_AUTOPILOT_LOCAL_ONLY`. | Empty |
| `product_plan_max_tokens` | Strict max estimated token budget (`ceil(chars / 4)`) enforced on `product/plan.md` by `pdd autopilot check-policy` | `6000` |
| `max_concurrent` | `auto` (continuous rolling launches paced by host load, with a separate emergency free-space check before each worker) or an explicit integer `1–16` | `auto` |
| `base` | Target branch for pull requests | `main` |
| `label` | Priority GitHub label | `pdd:autopilot` |
| `max_repair_rounds` | Repair rounds between reviews (2 = at most 3 review rounds) | `2` |
| `metrics` | `pdd metrics` defaults: `timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope` | Local timezone, `00:00`, 7 days |
| `trusted_users` | Extra GitHub logins whose comments Autopilot reads | Owner and write collaborators |
| `stage_approvers` | Owner-designated human GitHub logins who can approve Stage 1 for an organization repository | Empty |
| `protected_paths` | File globs that always require human merge. A pair such as `[aA]` matches either case of that letter. | `WORKFLOW.md`, `REVIEW.md`, `PRD.md`, `.pdd/autopilot/**`, `.github/workflows/**`, `.github/actions/**` |

A trusted triage file that still uses `needs-beef` produces a `retired_triage_label` warning in observe mode. It remains a policy violation in auto mode.

## 24/7 watch loop (`pdd autopilot watch`)

Run `pdd autopilot watch --once` for one attended drain, `pdd autopilot watch --shadow --once` for a read-only dry run with zero GitHub writes, or `pdd autopilot watch --install` to register a systemd (`Type=exec`, `KillMode=process`, `OOMPolicy=continue`) or launchd (`KeepAlive`, `AbandonProcessGroup`) supervisor unit. Remove the supervisor unit with `pdd autopilot watch --uninstall`; active workers run in detached process groups under kernel `flock` lease files and continue untouched.

- **North-Star `PRD.md` gate:** `pdd autopilot check-policy` reads `PRD.md` strictly from `origin/<base>`, warns above `4,000` tokens, refuses above `5,000` tokens, and protects `PRD.md` as mandatory. Every `pdd.autopilot.triage.v2` citation must match an exact substring of `origin/<base>:PRD.md`. Aligned enhancements with oversized surfaces build the simpler form (`adapted: true`); only real PRD conflicts emit a three-option `[DECIDE]` `A/B/C` card.
- **Receipt v2 and Full-Flow Live Coverage Audit:** `pdd.autopilot.receipt.v2` verifies Prompt Space ancestor commits (`prompt_space`), real-surface end-to-end proof (`live_after`), zero missed places (`coverage_audit.missed_places: 0`, `full_flow_live: true`), and cross-family blind review (`zero_missed_places: true`, `live_flows_verified: true`). `ship-check` fails closed on `undeclared_surface`, `protected_path_modified`, or `draft_pr_only: true`.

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
