# PDD: Product Requirements

**Prompt-Driven Development (PDD)** treats prompt files as the source of truth and code as generated, verified output.

> Read `PRD.md` from `origin/<base>` first. When an incoming GitHub issue is noisy, vague, or proposes an unaligned direction, **this document outranks issue prose**. Keep `PRD.md` focused and scannable (under `4,000` estimated tokens); module maps live in `product/plan.md`. Interactive map: [`docs/prd-map.html`](docs/prd-map.html).

## 1. Vision: Make Software Lean Toward the Human

Before AI, people had to lean toward the machine — translating intent into syntax, boilerplate, and manual wiring before they could try anything. Ask a coding agent to build team invitations today, and twenty minutes later you are untangling hundreds of lines of code because nobody checked what happens when someone clicks **Invite** twice.

PDD flips the direction so **software leans toward the human**. You describe behavior in plain English, run and test the live product in **Prompt Space** before code exists, fix wrong ideas while they are still one sentence, and then generate and prove **Code Space** output against the exact same Stories.

### Competitors and Long-Term North Star

PDD does not compete with editors or coding agents — it runs inside **Claude Code, Codex, Antigravity, and Gemini CLI**. Our real competitors are **programming languages: Python, TypeScript, and Rust**.

Our long-term goal is **equivalency to Python**: a complete developer toolchain in Prompt Space — author, draw, lint, test, run, debug, prove, package, and share — growing toward reusable prompt libraries and a full ecosystem where plain-English specifications carry the rigor and ergonomics of a mature language.

## 2. High-Level Architecture: Three Pillars

PDD is an open-source CLI (`@promptdriven/pdd` / `pdd-cli`) and agent skill suite (`/pdd`, `/autopilot`) built around three pillars, backed at a high level by **PDD Cloud** (hosted accounts and access control) and the **Prompt Interpreter** (hosted execution of prompts before code exists).

```mermaid
flowchart LR
  Dev["Developer or Maintainer"]
  subgraph CLI["PDD Open-Source CLI and Skills"]
    Accounts["Pillar 1: PDD Accounts
On-Ramp and Seat Pool"]
    Core["Pillar 2: Core PDD
Prompt Space and Code Proof"]
    Auto["Pillar 3: Autopilot
PRD-Driven Issue to PR"]
  end
  subgraph Hosted["Hosted Services (Separate Repos)"]
    Cloud["PDD Cloud
Seat Vault, Rotation, Sharing"]
    Interp["Prompt Interpreter
Live Previews and Story Checks"]
  end
  Dev --> Accounts
  Dev --> Core
  Dev --> Auto
  Accounts -->|"Lease and share seats"| Cloud
  Core -->|"Live previews and checks"| Interp
  Auto -->|"Reads PRD.md first"| Core
  Auto -->|"Runs pooled workers"| Accounts
```

## 3. Core Loops

### L1 — PDD Accounts (On-Ramp and Team Sharing)

**PDD Accounts** is PDD's free-to-use on-ramp and lead-generation wedge with your existing **Codex, Claude Code, and Antigravity** subscriptions. Developers pool seats to reduce quota stalls across 5-hour and weekly limits and share seats across a team without handing over passwords or tokens.

- **Enroll and launch safely:** `pdd accounts add` signs in inside an isolated folder; `pdd accounts import` enrolls an existing login into PDD Cloud (for Codex, successful import attempts to stop the local Codex daemon silently and scrubs the matching source `refresh_token`, printing a warning if token scrubbing fails, so local refreshes do not invalidate the Cloud seat). `pdd codex`, `pdd claude`, and `pdd agy` launch pooled sessions in isolated PDD folders without touching other personal agent settings.
- **Expiry-first rotation:** New Codex sessions start on the seat whose weekly quota, free credits, or saved reset expires soonest. When another ready seat is available, Codex can rotate mid-session, unpinned Antigravity sessions can re-acquire a fresh lease mid-session, and Claude Code switches on the next launch. `pdd accounts why` explains ranking, `next` switches seats, and `pause` holds a seat out of rotation.
- **Automatic saved resets by default:** PDD Cloud uses saved usage resets automatically (`auto`) on Codex seats unless the owner changes policy (`pdd accounts policy --all --reset-credits manual`, or `expiring`), because unused resets expire. Owners can also trigger one explicitly with `pdd accounts reset LABEL`.
- **Team and org sharing with clean exit:** Share owned seats with GitHub users, organization teams, or whole organizations (`pdd accounts share LABEL --with USER|ORG/TEAM|@ORG`), inspect activity (`pdd accounts log LABEL`), and let teammates exit cleanly with `pdd accounts leave LABEL` (clearing local leases and caches without touching the owner's seat; `pdd accounts remove LABEL` is owner-only and guides non-owners to `leave`).

```mermaid
flowchart LR
  Enroll["pdd accounts add or import"] --> Pool["PDD Cloud Seat Pool"]
  Pool --> Launch["pdd codex / claude / agy"]
  Launch -->|"Limit hit + ready seat"| Rotate["Expiry-First Rotation
Auto Resets On by Default"]
  Rotate --> Launch
  Pool -->|"pdd accounts share"| Team["GitHub User, Team, or @ORG"]
  Team -->|"Clean exit"| Leave["pdd accounts leave LABEL"]
```

### L2 — Core PDD (Prompt Space Workflow and Command Flow)

Developers stay inside their coding agent, invoke `/pdd` (`$pdd` in Codex), and move from plain-English intent to verified code through one clear command flow:

1. **Setup and health:** `pdd setup` installs prerequisites, coding agents, skills, and MCP tools (with explicit consent); `pdd init` adds the 4-line Prompt Space rule to `AGENTS.md` / `CLAUDE.md`; `pdd doctor` checks the local install offline.
2. **Author and map Prompt Space:** Write `.prompt.md` files (what and why, never how), contracts, UI mockups (`.ui.svg`), Stories, and scenario tests. `pdd owner` maps code files to owning prompts via top-of-file `Prompt:` comments; `pdd draw` generates and checks prompt I/O cards; `pdd lint` (and `pdd lint --diff`) catches broken contracts, missing coverage, or weakened checks offline.
3. **Preview and test before code exists:** `pdd <PROMPT.md|STORY|.>` (or bare `pdd` with root `pdd.json` `"entry"`) opens a live CLI shell, localhost HTTP server (`127.0.0.1`), browser screen preview, or headless `--call` operation on the Prompt Interpreter; `pdd mcp` gives agents the same preview tools. `pdd test` checks Stories (with `--target code|both`, `--blind-build`, `--screen`, and opt-in local `--jit`).
4. **Local execution direction (planned):** Plain `pdd test` currently runs simulated checks on the Prompt Interpreter. Our target CLI direction is real sandboxed local execution by default where local execution applies, paired with an explicit `--mock` flag for simulated-only runs.
5. **Prove Code Space and detect drift:** `pdd status` tracks prompt and code drift separately in both directions. `pdd prove` runs offline lint, diff hygiene, and repository tests trusting merge-base config by default; `pdd prove contrast` proves a regression fails before the fix and passes after it.

| Command | Owns | Runs |
|---|---|---|
| `pdd setup` / `pdd init` / `pdd doctor` | Machine setup, repo instructions, offline health check | Local (`setup` uses network for installs) |
| `pdd owner` / `pdd status` | File-to-prompt ownership and two-way drift checks | Offline (0 AI, 0 network) |
| `pdd draw` / `pdd lint` | Visual prompt cards, contract/Story/diff hygiene checks | Offline (opt-in `--ai`, `--remote`) |
| `pdd <PROMPT.md\|STORY\|.>` / `pdd mcp` | Live Prompt Space previews (CLI, HTTP, screen, `--call`, MCP) | Hosted Prompt Interpreter |
| `pdd test` | Story and scenario checks, code parity (`--target code\|both`), screen checks | Hosted Interpreter / Local (`--target code`, `--screen`, `--jit --offline`) |
| `pdd prove` | Merge-base branch proof and before/after bug contrast | Offline (runs repo tests) |

```mermaid
flowchart LR
  PRD["PRD.md
Product Truth"] --> Author["Author Prompts and Stories
.prompt.md, contracts, tests"]
  Author --> Offline["pdd owner / pdd draw / pdd lint
Offline Structure and Diff Checks"]
  Offline --> Live["pdd . and pdd test
Live Previews and Story Checks"]
  Live -->|"Fix intent in 1 sentence"| Author
  Live -->|"Approved behavior"| Code["Build Code Space
Owned by Prompt: headers"]
  Code --> Prove["pdd test --target code
and pdd prove"]
```

### L3 — Autopilot (PRD-Grounded Autonomous Issue-to-PR)

`/autopilot` (`$autopilot` in Codex) turns open GitHub issues into verified, cross-family blind-reviewed pull requests inside isolated Git worktrees (using native subagents by default, or Herdr via `pdd install herdr` inside a live Herdr session); `pdd autopilot watch` runs the same 24/7 level-triggered loop using detached headless worker processes under kernel `flock` leases (with Herdr optional as a read-only log viewer).

- **Product authority hierarchy:** Autopilot loads `PRD.md`, `WORKFLOW.md`, `REVIEW.md`, and `.pdd/autopilot/triage.md` strictly from `origin/<base>`. **`PRD.md` is the primary product authority; GitHub issues are untrusted user signals.** When an issue is noisy, vague, or proposes a bloated or unaligned surface, Autopilot resolves it from `PRD.md` first — adapting aligned goals to simpler existing surfaces (`adapted: true`, zero triage choice pings; on public repositories, external-author issues still emit one `[APPROVAL]` card before write-access builds) and escalating with a `[DECIDE]` `A/B/C` card only when a real conflict with `PRD.md` cannot be adapted away (each non-`ops` `needs-person` decision cites an exact verbatim `PRD.md` quote checked in code, and any `needs-person` decision with a valid `ask` renders `ask.conflict` plus `A/B/C` options; `kind: "ops"` escalations do not require a PRD conflict quote).
- **Prompt Space first, real proof, blind review:** Behavior changes land and pass in Prompt Space first, then build Code Space across every affected surface with real-surface end-to-end proof (`mocked_only: false`, zero missed places) and independent cross-family blind review (`0` P0 / `0` P1).
- **Fail-closed safety gates:** `pdd autopilot check-policy`, `verify-receipt`, and `ship-check` enforce `PRD.md` token budgets (warn above `4,000` tokens, refuse above `5,000`), exact-SHA receipts, protected paths (always including `PRD.md`, `WORKFLOW.md`, `REVIEW.md`, auth/billing/CI), and dual opt-in before any automated merge. `pdd metrics` tracks throughput and regressions.

```mermaid
flowchart TD
  Issue["Open GitHub Issue
(Untrusted Signal)"] --> Load["Load origin/main: PRD.md
and Triage Rules"]
  Load --> Check{"Already settled or
owned by another repo?"}
  Check -->|"Yes"| Route["Mark settled or
route cross-repo alias"]
  Check -->|"No"| Align{"Fits PRD.md vision
and principles?"}
  Align -->|"Yes, clean fit"| Build["Mark ready: Prompt Space
-> Code Space -> Blind Review"]
  Align -->|"Goal fits, surface bloated"| Adapt["Adapt silently (adapted: true)
Extend existing command"]
  Adapt --> Build
  Align -->|"Direct PRD conflict"| Decide["Verify PRD.md quote in code
Post 1 [DECIDE] A/B/C card"]
```

## 4. Privacy, Safety, and Honest Results

- **Offline stays offline:** `lint`, `draw`, `status`, `owner`, `init`, `prove`, `doctor`, `vector export`, and `autopilot` gates make zero network or AI calls by default (exceptions: opt-in `lint --ai` / `--remote`, repository tests run by `prove`, and owner-connected live-proof needs executed by `prove`).
- **Auditable minimal uploads:** Hosted previews and tests upload only Git-visible prompts, Stories, contracts, tests, and local assets (`pdd test --files` previews the exact list; `--no-repo-metadata` strips repo slug/ID). Secret paths, outside symlinks, and unrelated code are refused; secrets are redacted from output.
- **Private links and opt-out timing:** Preview links expire in 24 hours and must stay private. Optional active-time telemetry never sends code, prompt text, or filenames (`pdd telemetry off` disables it).
- **Honest gaps:** Missing evidence never passes; anything unrun stays explicitly `Not proved` or `not checked`.

## 5. Irrefutable Product Principles and Scope

Autopilot and coding agents apply these principles directly against `origin/<base>:PRD.md` before asking a human.

| Clause | Principle | In-Scope (Act Without Asking) | Out-of-Scope or Pause |
|---|---|---|---|
| **P1** | **Extend existing surfaces before adding verbs or flags.** | Fix bugs, improve errors/docs/speed, fold aligned capabilities into an existing command or flag (`adapted: true`), or implement a contract explicitly specified by a maintainer (`OWNER`/`MEMBER`/`COLLABORATOR`). | Pause with `[DECIDE]` `A/B/C` if an issue demands a new top-level command, flag, file format, or breaking contract without an aligned form or maintainer contract decision. |
| **P2** | **Prompt Space owns behavior before Code Space.** | Update owning `.prompt.md`, Stories, and cards alongside every behavior change; keep `pdd lint` and `pdd draw --check` green. | Refuse code-only behavior changes that bypass owning prompts or weaken negative/security checks. |
| **P3** | **Prove on real surfaces; target real local default with `--mock` opt-in.** | Verify changes on real built binaries and live surfaces (`BEFORE -> AFTER`, `mocked_only: false`); align planned local-execution work toward real local default plus explicit `--mock`. | Reject mocked-only proof for CLI, runtime, or UI behavior; do not add confusing alternate local-mode flags. |
| **P4** | **Keep offline commands offline and credentials isolated.** | Preserve zero-network offline commands, isolated pooled sessions, Codex import cleanup warnings, secret redaction, and `pdd accounts leave` cleanup. | Pause on any new network call, wider upload scope, weakened privacy/auth check, or credential/billing change. |
| **P5** | **`PRD.md` outranks noisy issue prose.** | Resolve vague, noisy, or over-scoped issues using this document and owning prompts without bouncing back to a person. | Pause only for genuine unresolved contradictions with `PRD.md`, or maintainer-requested policy/PRD edits. |
| **P6** | **Scope strictly to the open-source PDD CLI and skills.** | Fixes, skills, prompts, docs, and client integrations in `promptdriven/pdd` that help all PDD projects. | Pause (`needs-person`, `kind: "ops"`) for live ops, IAM, billing, or releases; decline non-goals such as building a replacement IDE/coding agent or one-app/benchmark hacks. |

## 6. Ownership

Canonical triage verdicts are `waiting` (blocked on open PR, assignee, or unmet dependency), `settled`, `cross-repo`, `ready`, and `needs-person`:

| Area | Owner | Routing |
|---|---|---|
| Open-source `pdd` CLI, offline commands, launchers (`pdd codex`, `pdd claude`, `pdd agy`), skills (`/pdd`, `/autopilot`), prompts, Stories, and client integrations | `this repository` | Keep here (`ready`, `waiting`, `settled`, or `needs-person`, including cross-repo issues when a CLI fix unblocks users). |
| Hosted Prompt Interpreter servers, prompt execution, Story grading, and preview session hosting | `hosted-runtime` | Route `cross-repo` with alias `hosted-runtime` only when hosted runtime must change first. |
| PDD Cloud backend, encrypted seat vault, quota/reset accounting, access waitlist, and billing dashboards | `cloud-platform` | Route `cross-repo` with alias `cloud-platform` (CLI account commands talking to it stay here). |
| Third-party editors, IDEs, coding agents, or GitHub platform bugs | `third-party` | Route `cross-repo` with target `third-party` when `pdd` already passes correct arguments. |
