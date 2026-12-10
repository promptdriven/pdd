# Workflows in depth

PDD provides one router skill, [`/pdd`](../skills/pdd/SKILL.md) (`$pdd` in Codex, `/pdd` in Claude Code, Antigravity, and Gemini CLI), backed by focused references in `skills/pdd/references/` and headless background execution via `pdd autopilot`.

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
   - [`skills/pdd/references/prompting.md`](../skills/pdd/references/prompting.md): module ownership, contracts, and prompt authoring.
   - [`skills/pdd/references/stories.md`](../skills/pdd/references/stories.md): Stories (`user_stories/*.md`) and scenario JSON (`tests/*.json`).
   - [`skills/pdd/references/ports-and-cli.md`](../skills/pdd/references/ports-and-cli.md): ports, interfaces, CLI programs, HTTP routes, and persistence.
   - [`skills/pdd/references/ui-and-screens.md`](../skills/pdd/references/ui-and-screens.md): screens in plain prose, realistic `.ui.svg` mockups, timers, keys and Prompt Interpreter previews.
   - [`skills/pdd/references/product.md`](../skills/pdd/references/product.md): multi-part roadmaps and shared contracts.
   - [`skills/pdd/references/verification.md`](../skills/pdd/references/verification.md): real-path verification, `pdd prove`, and independent review.
   - [`skills/pdd/references/formal.md`](../skills/pdd/references/formal.md): code-bound formal verification and mutation control (loaded only for invariant-heavy work).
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

| | Interactive (`/pdd` in your coding agent) | Autonomous (`pdd autopilot`) |
|---|---|---|
| Start | Invoke `/pdd` (Claude Code, Antigravity, Gemini CLI) or `$pdd` (Codex) in your repo | `pdd autopilot tick --issue N` or `pdd autopilot start --mode observe\|auto` |
| Isolation | Works directly in your checkout or chosen branch | Isolated Git worktree (`pdd/issue-<N>`) and single Workpad comment per issue |
| Inspection | `pdd status`, `pdd lint`, `pdd owner`, `pdd prove` | `pdd autopilot status [--json]`, `pdd autopilot cluster`, `pdd autopilot investigate` |
| Approvals | Person reviews and approves prompts in chat or GitHub PR review | Trusted `WORKFLOW.md` on `origin/<base>` sets `observe` or `auto` mode; `protected_paths` and required GitHub branch reviews still need a person |
| PRs and merges | Agent opens PRs and merges only on explicit human request | Autopilot opens one PR per issue; in `auto` mode merges or enqueues after verification, break-testing, cross-family blind review, and CI pass (in `observe` mode holds for a person to merge) |

## Headless Autopilot workflow (`pdd autopilot`)

Autopilot executes bounded, playbook-driven stages against GitHub issues using declarative provider commands in `WORKFLOW.md` (loaded strictly from trusted `origin/<base>`, falling back to the bundled playbooks in [`crates/pdd-autopilot/assets/playbooks/`](../crates/pdd-autopilot/assets/playbooks/WORKFLOW.md)).

1. **Customize playbooks (optional):** Run `pdd autopilot eject WORKFLOW.md` (or any playbook name such as `SOLVE.md` or `REVIEW.md`) to copy the bundled file into the repository (`WORKFLOW.md` or `.pdd/autopilot/<NAME>.md`), then commit and push it to your base branch.
2. **Plan the backlog:** `pdd autopilot cluster` runs the read-only `BACKLOG-PLANNER.md` playbook to identify independent work, small same-file bundles, and native `blocked-by` links.
3. **Run bounded ticks:** `pdd autopilot tick` (or `pdd autopilot start`) selects the next unblocked issue (prioritizing `pdd:autopilot`), strips untrusted external comments, runs read-only triage (`ISSUE-CLASSIFIER.md` and `ISSUE-BEEFER.md`), solves inside an isolated Git worktree (`SOLVE.md`), verifies deterministically (`verify-gate`), break-tests (`BREAK-IT.md`), and runs blind read-only review (`REVIEW.md`), updating one `## PDD Autopilot Workpad` comment in place.
4. **Land and guard post-merge health:** `LAND.md` handles open PR conflicts, trusted review threads, and CI fixes. In `auto` mode, Autopilot requires a cross-family reviewer provider, green checks on the exact `HEAD` SHA, and zero `protected_paths` edits. If post-merge base CI fails, a merged PR is reverted, or closed issues reopen, the circuit breaker trips back to `observe` mode until you run `pdd autopilot investigate` and `pdd autopilot stop --clear-breaker`.
5. **Inspect state:** `pdd autopilot status [--json]` reports the effective mode, workflow ref, runner state, circuit-breaker state, and recent JSONL ledger entries with zero AI calls.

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

`pdd setup` installs the `/pdd` and `/pdd-autopilot` skills globally into user skill folders without touching repository files:

| Agent | Global skills folder |
|---|---|
| Codex & Gemini CLI | `~/.agents/skills/` (also syncs existing marked `~/.codex/skills/` and `$CODEX_HOME/skills/`) |
| Claude Code | `~/.claude/skills/` or `$CLAUDE_CONFIG_DIR/skills/` (skips copying the bundled skills when the Claude Code plugin is installed, while cleaning marked retired skills) |
| Antigravity | `~/.gemini/config/skills/` (when Antigravity is detected or holds marked skills) |

Each copy managed by `pdd` carries `.pdd-skill.json`. `pdd setup`, `pdd update`, and once-per-version automatic sync update older or changed marked copies and remove marked retired split skills (`pdd-check`, `pdd-merge`, `pdd-setup`, `pdd-prompting`, `pdd-small-change`, `pdd-bug`, `pdd-feature`, `pdd-product`, `pdd-graph`) while preserving unmarked copies and symlinks untouched.
