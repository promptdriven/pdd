# Workflows in depth

PDD provides two skills installed by `pdd setup`: [`/pdd`](../skills/pdd/SKILL.md) (`$pdd` in Codex) backed by focused references in `skills/pdd/references/`, and [`/autopilot`](../skills/autopilot/SKILL.md) (`$autopilot` in Codex) for autonomous issue-to-PR workflows.

## The four modes inside `/pdd`

| Mode | Use it for |
|---|---|
| `feature` | New behavior: author or update the owning prompt, Story, tests, and implementation. |
| `bug` | Broken behavior: reproduce with a failing-first test, fix the owning prompt and code, and prove base-vs-head contrast. |
| `small-change` | Changes outside PDD (docs, guides, packages, config, CI, lockfiles, or test-only maintenance — never prompts, Stories, or product code). Product or prompt-owned code uses `bug` or `feature`. |
| `product` | Map a multi-part product, shared contracts, and staged runs (`pdd product status`, `pdd product next`, `pdd product start`). |

## Interactive workflow in your coding agent (`/pdd`)

Open Codex, Claude Code, Gemini CLI, or Antigravity in your repository and invoke `/pdd` (or `$pdd`):

```text
/pdd Add CSV export to the orders command.
/pdd Fix off-by-one pagination on empty results.
/pdd Update the README installation steps.
```

1. **Orient offline:** the agent runs `pdd status --json` (and `pdd owner <file...>` for planned files) to inspect prompts, Stories, tests, ownership headers, and `pdd.json` `verify.paths`.
2. **Load only the needed references on demand:**
   - [`skills/pdd/references/prompting.md`](../skills/pdd/references/prompting.md): module ownership, contracts, ports/CLI, and prompt authoring.
   - [`skills/pdd/references/stories.md`](../skills/pdd/references/stories.md): Stories (`user_stories/*.md`), scenario JSON (`tests/*.json`), simulation bindings, and `--live-local`.
   - [`skills/pdd/references/ui-and-screens.md`](../skills/pdd/references/ui-and-screens.md): screens in plain prose, realistic `.ui.svg` mockups, timers, keys and Prompt Interpreter previews.
   - [`skills/pdd/references/product.md`](../skills/pdd/references/product.md): multi-part roadmaps, shared contracts, and `product/architecture.md`.
   - [`skills/pdd/references/verification.md`](../skills/pdd/references/verification.md): real-path verification, property checks, `pdd prove`, and Deliberate-Break Probe.
   - [`skills/pdd/references/review.md`](../skills/pdd/references/review.md): 30-second human reader check, `pdd lint --ai`, external-premise challenge, and blind review.
3. **Author prompt space first (`feature` and prompt-level `bug`):**
   - For a `bug`, reproduce the defect first with the smallest failing test and check ownership. If the owning prompt is already right (a pure code bug), skip prompt edits and proceed straight to Red→Green TDD.
   - For a `feature` or prompt-level `bug`, edit the owning `prompts/*.prompt.md`, `user_stories/*.md`, and `tests/*.json` before changing product code. Keep 1 Story per cohesive standalone user loop, sizing Story count to genuinely independent user loops. Expected values come from the person and Stories, never from reading code output.
   - For `small-change` (non-product files only with zero owned/product code touched), skip prompts and Stories.
4. **Lint, test, and run:**
   - Run offline `pdd lint` (0 AI, 0 network) to catch structural, SVG, scenario, and diff problems immediately.
   - Run `pdd test --files STORY && pdd test STORY` on the PDD interpreter (with Node.js 22+, `pdd test --jit STORY` runs compiled operations locally and falls back to the interpreter for the rest), or `pdd STORY` / `pdd prompts/<app>.prompt.md` to run the program interactively on the Prompt Interpreter before writing code.
5. **Review and approve prompts:**
   - Review prompt changes in chat or on a GitHub pull request and reply in your own words. Never let an agent invent a person's decision or auto-merge without explicit permission.
6. **Build, prove, and review:**
   - Implement code from the approved prompts and keep `// Prompt: ...` headers or `pdd-bindings.json` current (`pdd status --changed --check`).
   - Run `pdd prove --base origin/main` to verify offline lint, diff checks, the repository test suite, and merge-base trusted `verify.paths` recipes. For bug fixes, prove base-vs-head contrast with `pdd prove --base origin/main --test "CMD" --expect "DEFECT_TEXT"`.
   - Use a writable Fresh Verifier (running real checks and a Deliberate-Break Probe) plus a Blind Read-Only Reviewer with clean file paths only.
   - Open one PR when authorized by the person (or a staged prompt PR when `product/plan.md` sets `Through: prompt-pr` / `pdd product start RUN --through prompt-pr`); merge only on an explicit human request under [Prompting guide §5](../skills/pdd/references/prompting.md#5-expected-values-approvals-and-merges).

## Two ways to run PDD

| | Interactive (`/pdd` in your coding agent) | Autonomous (`/autopilot` in your coding agent) |
|---|---|---|
| Start | Invoke `/pdd` (Antigravity, Claude Code, Gemini) or `$pdd` (Codex) in your repo | Invoke `/autopilot` (Antigravity, Claude Code, Gemini) or `$autopilot` (Codex); defaults to native subagents and auto-upgrades to Herdr Mission-Control when `herdr` is installed (`pdd install herdr`) |
| Isolation | Works directly in your checkout or chosen branch | Isolated Git worktree (`../wt-<repo>-issue-<N>`, branch `pdd/issue-<N>-<slug>`) per issue |
| Inspection | `pdd status`, `pdd lint`, `pdd owner`, `pdd prove` | `pdd autopilot [--json]`, `pdd metrics [--window DUR]`, `herdr workspace list` (in Herdr mode) |
| Approvals | Person reviews and approves prompts in chat or GitHub PR review | Trusted `WORKFLOW.md` on `origin/<base>` and personal profile set `observe` or `auto` mode; `protected_paths` and required GitHub branch reviews still need a person |
| PRs and merges | Agent opens PRs and merges only on explicit human request | Autopilot opens one PR per issue; in `auto` mode merges or enqueues after verification, break-testing, cross-family blind review, and CI pass (in `observe` mode holds for a person to merge) |

## Skill-first Autopilot workflow (`/autopilot`)

Autopilot executes bounded, playbook-driven gears against GitHub issues using trusted `WORKFLOW.md`, `REVIEW.md`, and `.pdd/autopilot/triage.md` loaded strictly from `origin/<base>` (with starter templates in [`skills/autopilot/templates/`](../skills/autopilot/templates/WORKFLOW.md)):

1. **Customize repository config (optional):** Copy starter `WORKFLOW.md` and `REVIEW.md` from `skills/autopilot/templates/`, commit, and merge them to your base branch (`code_space: on_demand` honors `/pdd`'s human prompt-approval gate by default, and `max_concurrent: auto` scales parallel disjoint lanes).
2. **Triage and fence (`triage-and-pick`):** Read-only classification skips issues with open PRs, detects regressions, fences expected files, and groups disjoint parallel lanes in `units.tsv`.
3. **Build and ship (`build-and-ship`):** Runs one Owner per issue in an isolated Git worktree (`../wt-<repo>-issue-<N>`), defaulting to native subagents and automatically upgrading to Herdr Mission-Control (`herdr workspace create` / `herdr pane run`) when `herdr` is on `PATH`. Runs Prompt Space before Code Space on PDD repos, captures real BEFORE → AFTER live proof and a Deliberate-Break Probe, opens one PR, and babysits CI.
4. **Review and land (`review-and-retro`):** Runs a 3-lane base-pinned review swarm (deterministic checks, independent live proof + break probe, cross-family blind review). In `auto` mode, lands only on green CI, cross-family `SHIP` on exact `<head_sha>`, and zero `protected_paths` edits. Use the host agent's native recurring schedule (`/schedule` / cron wakeup) to re-enter Step 0 continuously.
5. **Measure outcomes:** `pdd metrics [--window 24h]` reports PR quality, merge rate, regressions, and open backlog, and `pdd autopilot [--json]` prints the skill setup summary.

## Product plans (`pdd product`)

For multi-part products with shared contracts, use `/pdd` in `product` mode to plan `product/map.md`, `product/plan.md`, and `contracts/`, then track and prepare runs with:

- `pdd product status [--json] [--through prompt-pr|code]`
- `pdd product next [--through prompt-pr|code]`
- `pdd product start RUN [--no-run] [--agent codex|claude|gemini|agy|ENTRY] [--through prompt-pr|code] [--base BRANCH]` (creates or reuses the scoped run issue and prints a `/pdd` handoff prompt)

Each shared topic contract shows its entities in a Mermaid `erDiagram` that GitHub draws, then gives one field table per entity. Prompts link the exact section they need, such as `../../contracts/orders.md#order`, so each prompt loads only those sections:

````markdown
# Orders contract

Owner: server-1.

## Entity map

```mermaid
erDiagram
  OrderRequest ||..|| Order : "creates"
  Order {
    text id PK
    text status "Ordered, Ready or Refused"
  }
```

## Records

### Order
Writer: server. One customer's order and its status.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Same ID as its [OrderRequest](#orderrequest). |
| status | text | yes | `Ordered`, `Ready` or `Refused`. |

## Messages

### OrderRequest
The phone sends this to the server. It is never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Chosen by the phone. |
````

`product/architecture.md` is concise, diagram-first Markdown that you write and PDD never overwrites. `pdd product start` lists it in each new run issue when it exists:

````markdown
# Coffee pickup: architecture

## System overview

The phone sends orders to the server. The barista board reads them from the server and marks them ready.

```mermaid
flowchart LR
  phone["Phone app"] -->|"orders"| server["Order server"]
  barista["Barista board"] -->|"read and mark ready"| server
  server --> store[("Orders store")]
```

- **phone** — Customer ordering screen.
- **server** — Validates and saves orders.
- **barista** — Queue screen for shop staff.

## Journeys

### J1 — Order and pick up

- Customer submits an order on the phone; the server saves it as `Ordered`.
- The barista board shows the new order and marks it `Ready` for pickup.

## Design rules

- The phone and barista board dial the server; the server never dials devices.
````

The [product guide](../skills/pdd/references/product.md#4-topic-contracts) has the full rules. See [Build a whole product](build-a-whole-product.md) and [the CLI reference](cli.md).

## Where skills live

`pdd setup` installs the `/pdd` and `/autopilot` skills globally into user skill folders without touching repository files:

| Agent | Global skills folder |
|---|---|
| Codex & Gemini CLI | `~/.agents/skills/` (also syncs existing marked `~/.codex/skills/` and `$CODEX_HOME/skills/`) |
| Claude Code | `~/.claude/skills/` or `$CLAUDE_CONFIG_DIR/skills/` (skips copying the bundled skills when the Claude Code plugin is installed, while cleaning marked retired skills) |
| Antigravity | `~/.gemini/skills/` and `~/.gemini/config/skills/` (when Antigravity is detected or either folder holds marked skills) |

Each copy managed by `pdd` carries `.pdd-skill.json`. `pdd setup`, `pdd update`, and once-per-version automatic sync update older or changed marked copies and remove marked retired split skills (`pdd-autopilot`, `pdd-check`, `pdd-merge`, `pdd-setup`, `pdd-prompting`, `pdd-small-change`, `pdd-bug`, `pdd-feature`, `pdd-product`, `pdd-graph`) while preserving unmarked copies and symlinks untouched.
