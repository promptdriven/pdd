# Workflows in depth

PDD provides two bundled skills installed globally by `pdd setup`:

- **[`/pdd`](../skills/pdd/SKILL.md)** (`$pdd` in Codex; `/pdd` in Claude Code, Gemini CLI, and Antigravity) — interactive prompt-driven development backed by core and on-demand guides in `skills/pdd/references/`.
- **[`/autopilot`](../skills/autopilot/SKILL.md)** (`$autopilot` in Codex; `/autopilot` in Claude Code, Gemini CLI, and Antigravity) — GitHub issue-to-PR workflow using native subagents by default and Herdr Mission-Control when the caller is attached to a live Herdr session. The offline `pdd autopilot` guide explains the safety gates, and `pdd metrics` reports throughput.

## The four modes inside `/pdd`

| Mode | Use it for |
|---|---|
| `product` | Plan a multi-part product with `product/map.md`, `product/plan.md`, `product/architecture.md`, shared topic contracts in `contracts/`, and cross-part journeys (`pdd test --journeys`). |
| `bug` | Broken behavior: reproduce first with a failing test, check ownership, fix the owning prompt (when needed) and code, and prove base-vs-head contrast with `pdd prove contrast`. |
| `feature` | New or changed behavior: author or update the owning prompt, `.prompt.svg` card, `.ui.svg` mockup (for UI), Story, tests, and implementation. |
| `small-change` | Non-product paths only (docs, guides, config, CI, lockfiles, or test maintenance — `0` owned or product files touched). |

## Interactive workflow in your coding agent (`/pdd`)

Open **Codex**, **Claude Code**, **Gemini CLI**, or **Antigravity** in your repository and invoke `/pdd` (or `$pdd`):

```text
/pdd Add CSV export to the orders command.
/pdd Fix off-by-one pagination on empty results.
/pdd Update the README installation steps.
```

1. **Orient offline:** The agent runs `pdd status --json` (and `pdd owner <file...>` for planned files) to inspect prompts, Stories, tests, ownership headers, and `pdd.json` `verify.checks`.
2. **Load only the needed references on demand:**
   - Module ownership, prompt layout, and `// Prompt:` headers. [Prompting guide](../skills/pdd/references/prompting.md)
   - Acceptance criteria and compact scenario JSON. [Story guide](../skills/pdd/references/stories.md)
   - External ports, CLI boundaries, `kind: native-only`, and brownfield adoption. [Ports and native code](../skills/pdd/references/ports-and-native.md)
   - Shared worlds, simulation bindings, faults, and `--live-local`. [Story harnesses](../skills/pdd/references/story-harnesses.md)
   - [`skills/pdd/references/ui-and-screens.md`](../skills/pdd/references/ui-and-screens.md): UI screens in plain prose, `.ui.svg` mockups, `Fidelity:`, timers, keys, and live runs.
   - [`skills/pdd/references/product.md`](../skills/pdd/references/product.md): multi-part roadmaps, topic contracts, and `product/architecture.md`.
   - [`skills/pdd/references/verification.md`](../skills/pdd/references/verification.md): real-path verification, property checks, Deliberate-Break Probe, and `pdd prove`.
   - [`skills/pdd/references/review.md`](../skills/pdd/references/review.md): 30-second human reader check, `pdd lint --ai`, external-premise challenge, and blind review.
3. **Author Prompt Space first (`feature` and prompt-level `bug`):**
   - For a `bug`, reproduce the defect first with the smallest failing test and check ownership. If the owning prompt is already right (a pure code bug), proceed straight to Red→Green TDD.
   - For a `feature` or prompt-level `bug`, author or update `prompts/*.prompt.md`, `.ui.svg` mockups (for UI screens), `user_stories/*.md`, and `tests/*.json` before changing product code. Expected values come from the person and Stories, never from code output.
   - For `small-change` (non-product files only with zero owned/product files touched), edit directly without prompts or Stories.
4. **Draw, lint, test, and run:**
   - Run offline `pdd lint --fix` to sync `<stem>.prompt.svg` cards and lint (0 AI, 0 network) to catch structural, SVG, contract-cap, and scenario issues immediately. Add `pdd lint --ai` for advisory read-only semantic review.
   - Run `pdd test --jit [STORY...]` (Node.js >= 22.16.0; falls back to plain `pdd test [STORY...]` on exit `2`/`5`) to verify Stories on the Prompt Interpreter, and run live previews with `pdd <PROMPT.md|STORY|.>`.
5. **Review and approve prompts:**
   - Share the 1-screen Story/cases summary and real check/live results in chat or GitHub PR review, then wait for the person's approval before Code Space. Never invent a person's decision.
6. **Build, prove, and review:**
   - Implement code from the approved prompts and keep top-of-file owner lines current (`pdd status --changed --check`).
   - Run `pdd prove --base origin/main` for offline diff lint, diff hygiene, matched `verify.checks`, and native repository tests. It trusts merge-base configuration by default (`--trust-base`); pass `--trust-worktree` to opt into local configuration, or `--isolated` to run in a disposable Git worktree. For bug fixes, run `pdd prove contrast --base origin/main --test "CMD" --expect "DEFECT_TEXT"`.
   - On non-trivial changes, run a writable Fresh Verifier (with a Deliberate-Break Probe) plus a Blind Read-Only Reviewer using clean file paths only.
   - Open one PR when ready (or a staged prompt PR when `product/plan.md` sets `Through: prompt-pr`); merge only on an explicit human request under [Prompting guide §5](../skills/pdd/references/prompting.md#5-expected-values-approvals-and-merges).
   - For `Through: prompt-pr` and multi-wave brownfield workflows, edit the Story's single `tests/<name>.json` file directly in place (never create `.delta.json` companion forks): prompt-only PRs run Prompt Space only, code PRs scope `pdd test --target code --affected` strictly to changed modules, rare mixed-module edits mark an unimplemented step with 1 line `"target": "prompt"` until Code Space catches up, and `pdd lint --diff` enforces `dropped-negative-probes` on surviving criteria.

## Live testing

1. Put safe local live tests in `verify.checks` or the native suite. Use localhost and temporary state or `HOME` so they can run unattended without personal credentials or external spend.
2. Run heavy emulators and OS matrices in CI. For a check that also runs on a capable local host, declare its `needs` in `verify.checks`. A matched check with a missing capability reports `Not proved`.
3. Use a repository-authored `.pdd/live-test.md` for credentialed, staging, or paid tests. Document isolated state and test accounts, read-only smoke commands, a `## Do not run` section, and steps that need human approval. When that file exists, `pdd prove` prints a reminder and leaves execution to the person or agent following the runbook.

## Two ways to run PDD

| | Interactive (`/pdd`) | Autonomous (`/autopilot`) |
|---|---|---|
| Start | `/pdd` (Claude Code, Gemini CLI, Antigravity) or `$pdd` (Codex) | `/autopilot` (Claude Code, Gemini CLI, Antigravity) or `$autopilot` (Codex); run `pdd autopilot` for a quick offline guide |
| Runner | Current agent chat | Herdr Mission-Control inside an attached Herdr session, native subagents by default, or headless execution with `runner: exec` |
| Isolation | Current checkout or topic branch | Isolated Git worktree (`../wt-<repo>-issue-<N>`) and branch (`pdd/issue-<N>-<slug>`) per issue |
| Verification | `pdd draw`, `pdd lint`, `pdd test`, `pdd prove` | 3-lane Lead verification at exact `<head_sha>`: deterministic gates, BEFORE/AFTER live proof + Deliberate-Break Probe, and cross-family blind audit |
| Approvals & merges | Person approves prompts and merges PRs | Trusted `origin/<base>:WORKFLOW.md` + personal profile (`observe` by default; `auto` requires both files set to `mode: auto`, cross-family `SHIP`, zero protected paths, and green CI) |

## Autonomous Autopilot workflow (`/autopilot`)

`/autopilot` runs inside your coding agent using three playbooks in [`skills/autopilot/playbooks/`](../skills/autopilot/SKILL.md) and reads repository policy strictly from `git show origin/<base>:<path>` (`PRD.md`, `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, `product/plan.md`):

1. **Customize repository policy (optional):** Copy the starter `PRD.md`, `WORKFLOW.md`, and `REVIEW.md` from [`skills/autopilot/templates/`](../skills/autopilot/templates/), commit them, and merge them into your base branch (`max_concurrent: auto` scales parallel disjoint lanes).
2. **Triage and fence (`triage-and-pick`):** Read-only classification checks issues against `origin/<base>:PRD.md` first (outranking noisy issue prose), skips issues with open PRs, detects regressions, fences expected files, and groups disjoint parallel lanes in `units.tsv`.
3. **Build and prove (`build-and-ship`):** Assigns one Owner per unit in an isolated Git worktree (`../wt-<repo>-issue-<N>`). An attached Herdr runner registers it with `herdr worktree open --path <worktree> --no-focus`. The owner aligns new features with `PRD.md` (primary product authority) and `product/plan.md` (module map), and proves Prompt Space before Code Space. The lane reproduces the defect, proves the fix on the real surface, runs a Deliberate-Break Probe, opens the authorized PR, and records a `pdd.autopilot.receipt.v2` receipt.
4. **Review, retro, daily miss-triage & ship (`review-and-retro`):** Runs a 3-lane base-pinned review swarm at the exact `<head_sha>` (deterministic gates, independent live proof + break probe, and separate cross-family blind audit against `REVIEW.md`), enforced by `pdd autopilot check-policy`, `verify-receipt`, and `ship-check`. In `observe` mode, `ship-check` refuses auto-merge (`observe_mode_inbox_only`) and posts a `[SHIP]` Founder Inbox card; in `auto` mode, merges only when BOTH `WORKFLOW.md` and personal profile set `mode: auto`, the issue is not operator-marked, and `ship-check --ci-green` exits `0`. Retrospectives promote repeating steps into repo-specific Prompt-Space specs, and a daily high-reasoning cross-family miss-triage report explains skipped issues. Use the host agent's native recurring schedule (`/schedule` / cron wakeup) to re-enter Step 0 continuously.
5. **Scale and measure:** Install Herdr Mission-Control with `pdd install herdr` to watch parallel workers live in `--session pdd-autopilot-<repo>` and mix CLI families (`pdd agy`, `pdd codex`, `pdd claude`). Track PR throughput, merge conversion, and regressions with `pdd metrics --window 24h` (or `--window 7d`), and print the skill setup summary with `pdd autopilot [--json]`.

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

Cross-part journeys live in `user_stories/journeys/J1-<slug>.md` with paired `tests/J1.json` and are checked with `pdd test --journeys [J1]` in Prompt Space and unmocked `verify.checks` recipes via `pdd prove` in Code Space. See [Build a whole product](build-a-whole-product.md) and the [product reference](../skills/pdd/references/product.md).

## Where skills live

`pdd setup` installs the `/pdd` and `/autopilot` skills globally into user skill folders without touching repository files:

| Agent | Global skills folder |
|---|---|
| Codex & Gemini CLI | `~/.agents/skills/` (also syncs existing marked `~/.codex/skills/` and `$CODEX_HOME/skills/`) |
| Claude Code | `~/.claude/skills/` or `$CLAUDE_CONFIG_DIR/skills/` (skips duplicating bundled skills when the Claude Code plugin is installed, while cleaning marked retired skills) |
| Antigravity | `~/.gemini/skills/` and `~/.gemini/config/skills/` (when Antigravity is detected or either folder holds marked skills) |

Each copy managed by `pdd` carries `.pdd-skill.json`. `pdd setup`, `pdd update`, and once-per-version automatic sync update older or differing marked copies and remove marked retired split skills while leaving unmarked custom skills and developer checkout symlinks untouched.
