# Workflows in depth

PDD provides two bundled skills installed globally by `pdd setup`:

- **[`/pdd`](../skills/pdd/SKILL.md)** (`$pdd` in Codex; `/pdd` in Claude Code, Antigravity, and Gemini CLI) — interactive prompt-driven development backed by six on-demand references in `skills/pdd/references/`.
- **[`/autopilot`](../skills/autopilot/SKILL.md)** (`$autopilot` in Codex; `/autopilot` in Claude Code, Antigravity, and Gemini CLI) — plus headless `pdd autopilot` in Rust (`crates/pdd-autopilot`) for unattended GitHub issue-to-PR workflows.

## The four modes inside `/pdd`

| Mode | Use it for |
|---|---|
| `product` | Plan a multi-part product with `product/map.md`, `product/plan.md`, `product/architecture.md`, shared topic contracts in `contracts/`, and cross-part journeys (`pdd test --journeys`). |
| `bug` | Broken behavior: reproduce first with a failing test, check ownership, fix the owning prompt (when needed) and code, and prove base-vs-head contrast with `pdd prove`. |
| `feature` | New or changed behavior: author or update the owning prompt, `.prompt.svg` card, `.ui.svg` mockup (for UI), Story, tests, and implementation. |
| `small-change` | Non-product paths only (docs, guides, config, CI, lockfiles, or test maintenance — `0` owned or product files touched). |

## Interactive workflow in your coding agent (`/pdd`)

Open **Claude Code**, **Codex**, **Antigravity**, or **Gemini CLI** in your repository and invoke `/pdd` (or `$pdd`):

```text
/pdd Add CSV export to the orders command.
/pdd Fix off-by-one pagination on empty results.
/pdd Update the README installation steps.
```

1. **Orient offline:** The agent runs `pdd status --json` (and `pdd owner <file...>` for planned files) to inspect prompts, Stories, tests, ownership headers, and `pdd.json` `verify.paths`.
2. **Load only the needed references on demand:**
   - [`skills/pdd/references/prompting.md`](../skills/pdd/references/prompting.md): module ownership, `<details>` spine, `// Prompt:` headers, ports/CLI, and `kind: native-only`.
   - [`skills/pdd/references/stories.md`](../skills/pdd/references/stories.md): Stories (`user_stories/*.md`), compact scenario JSON (`tests/*.json`), simulation bindings, and `--live-local`.
   - [`skills/pdd/references/ui-and-screens.md`](../skills/pdd/references/ui-and-screens.md): UI screens in plain prose, `.ui.svg` mockups, `Fidelity:`, timers, keys, and live runs.
   - [`skills/pdd/references/product.md`](../skills/pdd/references/product.md): multi-part roadmaps, topic contracts, and `product/architecture.md`.
   - [`skills/pdd/references/verification.md`](../skills/pdd/references/verification.md): real-path verification, property checks, Deliberate-Break Probe, and `pdd prove`.
   - [`skills/pdd/references/review.md`](../skills/pdd/references/review.md): 30-second human reader check, `pdd lint --ai`, external-premise challenge, and blind review.
3. **Author Prompt Space first (`feature` and prompt-level `bug`):**
   - For a `bug`, reproduce the defect first with the smallest failing test and check ownership. If the owning prompt is already right (a pure code bug), proceed straight to Red→Green TDD.
   - For a `feature` or prompt-level `bug`, author or update `prompts/*.prompt.md`, `.ui.svg` mockups (for UI screens), `user_stories/*.md`, and `tests/*.json` before changing product code. Expected values come from the person and Stories, never from code output.
   - For `small-change` (non-product files only with zero owned/product files touched), edit directly without prompts or Stories.
4. **Draw, lint, test, and run:**
   - Run offline `pdd draw` (generating `<stem>.prompt.svg` cards) and `pdd lint` (0 AI, 0 network) to catch structural, SVG, contract-cap, and scenario issues immediately. Add `pdd lint --ai` for advisory read-only semantic review.
   - Run `pdd test --jit [STORY...]` (Node.js >= 22.16.0; falls back to plain `pdd test [STORY...]` on exit `2`/`5`) to verify Stories on the Prompt Interpreter, and run live previews with `pdd run <PROMPT.md|STORY|.>` (or shorthand `pdd <PROMPT.md|STORY|.>`).
5. **Review and approve prompts:**
   - Share the 1-screen Story/cases summary and real check/live results in chat or GitHub PR review, then wait for the person's approval before Code Space. Never invent a person's decision.
6. **Build, prove, and review:**
   - Implement code from the approved prompts and keep `// Prompt: ...` headers or `pdd-bindings.json` current (`pdd status --changed --check`).
   - Run `pdd prove --base origin/main` to verify offline diff lint, diff hygiene, native repository tests, auto-discovered formal/property suites, and merge-base trusted `verify.paths` recipes. For bug fixes, prove base-vs-head contrast with `pdd prove --base origin/main --test "CMD" --expect "DEFECT_TEXT"`.
   - On non-trivial changes, run a writable Fresh Verifier (with a Deliberate-Break Probe) plus a Blind Read-Only Reviewer using clean file paths only.
   - Open one PR when ready (or a staged prompt PR when `product/plan.md` sets `Through: prompt-pr`); merge only on an explicit human request under [Prompting guide §5](../skills/pdd/references/prompting.md#5-expected-values-approvals-and-merges).

## Three ways to run PDD

| | Interactive (`/pdd`) | Interactive Autopilot (`/autopilot`) | Headless Autopilot (`pdd autopilot`) |
|---|---|---|---|
| Start | `/pdd` (Claude Code, Antigravity, Gemini) or `$pdd` (Codex) | `/autopilot` or `$autopilot` in your agent | `pdd autopilot tick --issue N` or `pdd autopilot start` |
| Isolation | Current checkout or topic branch | Isolated Git worktree (`../wt-<repo>-issue-<N>`) per issue | Isolated Git worktree (`pdd/issue-<N>`) and single Workpad comment |
| Verification | `pdd draw`, `pdd lint`, `pdd test`, `pdd prove` | 3-lane Lead verification (gates, BEFORE/AFTER live proof, blind review) | Deterministic `verify-gate`, `BREAK-IT.md`, and blind `REVIEW.md` |
| Approvals & merges | Person approves prompts and merges PRs | Trusted `origin/<base>` `WORKFLOW.md` + personal profile (`observe` by default) | Trusted `origin/<base>` `WORKFLOW.md` (`observe` by default; `auto` needs cross-family review + CI + zero protected paths) |

## Headless Autopilot workflow (`pdd autopilot`)

`pdd autopilot` runs natively in Rust (`crates/pdd-autopilot`) using bounded, playbook-driven stages against GitHub issues. It loads `WORKFLOW.md` and `.pdd/autopilot/*.md` strictly from trusted `origin/<base>`, falling back to the nine bundled playbooks in [`crates/pdd-autopilot/assets/playbooks/`](../crates/pdd-autopilot/assets/playbooks/WORKFLOW.md):

1. **Customize playbooks (optional):** Run `pdd autopilot eject WORKFLOW.md` (or any playbook such as `SOLVE.md` or `REVIEW.md`) to copy the bundled file into the repository, then commit and push it to your base branch.
2. **Plan the backlog:** `pdd autopilot cluster` runs the read-only `BACKLOG-PLANNER.md` playbook to group independent work, small same-file bundles, and native `blocked-by` links.
3. **Run bounded ticks:** `pdd autopilot tick` (or `pdd autopilot start`) selects the next eligible issue (prioritizing `pdd:autopilot`), strips untrusted external comments, runs read-only triage (`ISSUE-CLASSIFIER.md` and `ISSUE-BEEFER.md`), solves inside an isolated Git worktree (`SOLVE.md`), verifies deterministically (`verify-gate`), break-tests (`BREAK-IT.md`), and runs blind read-only review (`REVIEW.md`), updating one `## PDD Autopilot Workpad` comment in place.
4. **Land and guard post-merge health:** `LAND.md` handles open PR conflicts, trusted review threads, and CI fixes. In `auto` mode, Autopilot requires a cross-family reviewer provider, green checks on the exact `HEAD` SHA, and zero `protected_paths` edits. If post-merge base CI fails, an Autopilot PR is reverted, or closed issues reopen, the circuit breaker trips back to `observe` mode until you run `pdd autopilot investigate` and `pdd autopilot stop --clear-breaker`.
5. **Inspect state:** `pdd autopilot status [--json]` reports effective mode, workflow ref, runner state, machine capacity, circuit-breaker state, and recent JSONL ledger entries with zero AI calls.

## Multi-part product workflow (`/pdd` in `product` mode)

For multi-part products with shared contracts, `/pdd` in `product` mode authors `product/map.md`, `product/plan.md`, `product/architecture.md`, and `contracts/<topic>.md` plus `contracts/world.md` and `contracts/seed-world.json`:

Each shared topic contract shows its entities in a Mermaid `erDiagram` under `## Entity map`, followed by four-column field tables (`Field | Type | Req | Rules`) under `## Records` (with one `Writer:`) and `## Messages`. Prompts link exact sections (such as `../../contracts/orders.md#order`) inside `<details>` under `## Dependencies` so every prompt stays within the 64 KiB contract cap:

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

`product/architecture.md` is concise, diagram-first Markdown that you write and PDD preserves:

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

Cross-part journeys live in `user_stories/journeys/J1-<slug>.md` with paired `tests/J1.json` and are checked with `pdd test --journeys [J1]` in Prompt Space and unmocked `verify.paths` recipes via `pdd prove` in Code Space. See [Build a whole product](build-a-whole-product.md) and the [product reference](../skills/pdd/references/product.md).

## Where skills live

`pdd setup` installs the `/pdd` and `/autopilot` skills globally into user skill folders without touching repository files:

| Agent | Global skills folder |
|---|---|
| Codex & Gemini CLI | `~/.agents/skills/` (also syncs existing marked `~/.codex/skills/` and `$CODEX_HOME/skills/`) |
| Claude Code | `~/.claude/skills/` or `$CLAUDE_CONFIG_DIR/skills/` (skips duplicating bundled skills when the Claude Code plugin is installed, while cleaning marked retired skills) |
| Antigravity | `~/.gemini/skills/` and `~/.gemini/config/skills/` (when Antigravity is detected or either folder holds marked skills) |

Each copy managed by `pdd` carries `.pdd-skill.json`. `pdd setup`, `pdd update`, and once-per-version automatic sync update older or differing marked copies and remove marked retired split skills while leaving unmarked custom skills and developer checkout symlinks untouched.
