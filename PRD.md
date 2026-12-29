# PDD — Prompt-Driven Development

**Prompts are the source of truth. Code is generated, verified output.**

**Prompt-Driven Development (PDD)** makes software lean toward the human. Before AI, people leaned toward the machine — writing syntax, boilerplate, and wiring before they could try anything. With PDD, you describe behavior in plain English, run and test the live product in **Prompt Space** before code exists, fix wrong ideas while they are one sentence, and verify **Code Space** against the exact same Stories.

## 1. Vision and North Star

PDD runs *inside* **Claude Code, Codex, and Antigravity** — it does not compete with editors or coding agents. Our real competitors are **programming languages: Python, TypeScript, and Rust**.

Our North Star is **equivalency to Python** as a universal developer toolchain: a complete Prompt Space ecosystem — growing toward reusable prompt libraries — built on one rock-solid core for **any project in any language**: a 3-file Python script, SaaS web app, Unity or Godot game, native SwiftUI or Compose app, C++ or Arduino firmware, Solidity contract, ML notebook, Terraform or Kubernetes stack, plugin, or 50-service monorepo — even **without Git** or an automated test runner.

## 2. The Big Picture: Three Pillars

**Core PDD** is the product (Prompt Space authoring, two-way JIT, and Code Space proof). **PDD Accounts** is our free on-ramp and lead-gen wedge that removes quota stalls. **Autopilot** turns GitHub issues into verified, blind-reviewed PRs governed by this PRD. Hosted services (**PDD Cloud** and the **Prompt Interpreter**) live in separate repositories.

```mermaid
flowchart LR
    Dev["Developer & Agent"]
    subgraph CLI["PDD Open-Source CLI & Skills"]
        P1["1. PDD Accounts\nFree On-Ramp & Seat Pool"]
        P2["2. Core PDD\nPrompt Space & Code Proof"]
        P3["3. Autopilot\nPRD-Driven Issue to PR"]
    end
    subgraph Hosted["Hosted Services (Separate Repos)"]
        Cloud["PDD Cloud\nSeat Vault & Sharing"]
        Interp["Prompt Interpreter\nLive Previews & Simulation"]
    end
    Host["Local Universal Host\npdd.door.v2"]

    Dev --> P1 & P2 & P3
    P1 -->|"leases & sharing"| Cloud
    P2 -->|"prompts & previews"| Interp
    P2 -->|"ready local code"| Host
    P3 -->|"pooled seats"| P1
    P3 -->|"builds & proves"| P2
    PRD["PRD.md on origin/main"] -->|"governs"| P3
```

## 3. Pillar 1 — PDD Accounts (Free On-Ramp and Team Sharing)

Free to use with your existing **Codex, Claude Code, and Antigravity** subscriptions. Pool seats so 5-hour or weekly quota limits never stall your work, and share seats across a team or org without handing over passwords or tokens.

```mermaid
flowchart LR
    Enroll["add / import"] --> Pool["PDD Cloud Seat Pool"]
    Pool --> Opt["Expiry-First Optimizer"]
    Pool --> Pin["--account LABEL"]
    Opt --> Run["pdd codex · claude · agy\nIsolated Launch"]
    Pin --> Run
    Run -->|"quota hit"| Opt
    Pool -->|"share access"| Team["USER · ORG/TEAM · @ORG"]
    Team -->|"clean exit"| Leave["pdd accounts leave"]
```

**One optimizer everywhere — "use first what you lose first."** Across every provider, failover, and `why`, PDD picks the eligible seat whose weekly quota, free credits, or saved reset expires soonest (6-hour buckets prevent needless hopping).

| Task | Everyday controls |
|---|---|
| **Enroll** | `pdd accounts add` or `import [--from PATH]`. All 3 providers support `--loop`, `--with`, `--replace` (`--device-auth` is Codex-only). Codex import pauses local background refreshes to protect the Cloud seat. |
| **Launch** | `pdd codex`, `pdd claude`, `pdd agy` run in isolated folders without touching personal agent settings. Pin with `--account LABEL`. |
| **Inspect** | `pdd accounts [--fresh] [--provider NAME] [--active]` gives a fast cached view in local time (Pool Summary for 40+ seats). Inspect one seat with `pdd accounts <LABEL> [--fresh]`. |
| **Steer** | All 3 providers support `whoami`, plain-English `log`, `why`, `next`, `pause`, `unpause`. Pausing skips new launches without ending live sessions. |
| **Share** | Share with GitHub `USER`, `ORG/TEAM`, or `@ORG`. Teammates exit safely with `pdd accounts leave LABEL`; `remove` is owner-only and confirms first. |

**Four policy switches:** `--reset-credits` (automatic saved resets ON by default with 24h/48h refill guards; manual `reset` is owner-only), `--extra-credits`, `--shared-extra-credits` (`off` by default for bought credits), and `--free-credits-until`.

## 4. Pillar 2 — Core PDD (Everyday Human Flow)

Five everyday commands take any project in any language from plain-English intent to verified code — **without requiring Git or a test runner** (Git adds branch history and `--changed`).

```mermaid
flowchart LR
    Init["pdd init\nAny Folder & Language"] --> Author["Write Prompts & Stories\nPlain English + owns:"]
    Author --> Lint["pdd lint\nOffline, 0 AI"]
    Lint --> Run["pdd . / pdd PROMPT.md|STORY\nLive App Before Code"]
    Run -->|"fix in 1 sentence"| Author
    Run --> Test["pdd test\nVerify Both Spaces"]
    Test --> Status["pdd status\nOwners, Runs, Drift"]
    Status --> Author
```

| Command | What it does | Everyday flags |
|---|---|---|
| `pdd init` | Starts PDD in any folder and asks for your check command (`"ask"` for human checks). | None |
| `pdd status [TARGET]` | Home screen: prompts, Stories, file owners, active runs, and two-way prompt/code drift. | `--graph` |
| `pdd lint [TARGET]` | Offline checks (0 AI): structure, contracts, Story coverage; blocks silent deletion of negative/security checks. | `--fix`, `--changed` |
| `pdd .` / `pdd <PROMPT.md\|STORY>` | Runs a prompt, Story, or connected multi-part app live in one shared session (browser screen, `127.0.0.1` HTTP, or CLI shell). | `--port`, `--call`, `--stop` |
| `pdd test [TARGET]` | Runs Stories on real code where ready and prompts elsewhere (`--mock` all simulated, `--code` real code only). | `--mock` or `--code`, `--changed`, `--failed`, `--fresh` |

**Machine commands:** `pdd setup` (skills, MCP, access, opt-in telemetry), `pdd doctor` (read-only health, hosts-file, and Cloud Accounts TLS check), `pdd update`, `pdd uninstall`.

### Universal project model

- **Ownership for any asset:** Every prompt supports `owns:` for files and folders — JSON, SQL, Terraform, notebooks, Unity scenes, binaries, generated code, or whole directories (`Prompt:` comments are an optional shortcut).
- **One graph, one optional `pdd.json`:** One Rust product graph powers every command. The nearest optional `pdd.json` declares parts/surfaces (explicit `kind`, start/check commands, `door` targets) plus `"ask"` for hardware, game feel, audio, or visual craft.

### Two-way universal JIT (automatic under the hood)

One local **Universal Host** (`pdd.door.v2`) runs real code and prompts together in one shared session.

```mermaid
flowchart LR
    New["New Idea"] --> Spec["Prompts & Stories"]
    Old["Existing Code"] -->|"capture behavior"| Spec
    Spec --> Host["Universal Host\npdd.door.v2"]
    Host -->|"ready"| Local["Local Real Code ($0)"]
    Host -->|"prompt-only / stale"| Interp["Prompt Interpreter"]
    Interp -->|"frequent use"| Local
    Local -->|"code edited alone"| Spec
```

- **New projects (prompt to fast real code):** Two hashes (prompt + proof) track seven states (`ready`, `prompt-only`, `stale`, etc.). `ready` parts run locally in ms for `$0` beside `prompt-only`/stale parts on the Prompt Interpreter. Frequent use auto-builds real code in the project's language and folders, unless turned off. A change to an existing file waits as a diff until accepted. Code-only edits propose a prompt sync.
- **Existing projects come first (old code to Prompt Space):** Adopt PDD one module at a time: plan import batches offline → capture real behavior → generate evidence-only prompts and Stories → run old code and new prompts side by side on the Universal Host → prove exact measured parity.
- **One universal `door` protocol:** `pdd.door.v2` is a ~12-line adapter per language/platform (`call`, `result/error`, `port`, `open`, `look`) across JS/TS, Python, Rust, and future languages — so 100% of Stories (seeds, saved state, mocked ports, screens) replay unchanged in Code Space.

### Platform-agnostic screens

```mermaid
flowchart LR
    Prompt["Screen Prompt\nWords & Logical Controls"] --> Interp["Prompt Interpreter\nClickable Preview + Snapshot"]
    Prompt --> Stories["Stories with see Checks"]
    Stories --> Drivers["Door Drivers\nWeb ARIA · Maestro · PTY"]
    Drivers --> Result["Behavior: Pass/Fail\nLook: Side-by-Side Screenshots"]
    Interp -.->|"approved snapshot"| Result
```

Describe screens in plain words with logical controls (`new-game | button`) and `["see", ...]` Stories. The **Prompt Interpreter** renders the clickable preview and saves a snapshot of what you approved. Code Space replays the exact same Stories via platform `door` drivers (Chrome ARIA for web, Maestro for iOS/Android/React Native/Flutter, PTY for terminals) and shows side-by-side screenshots for human review. Visual mockups (PNG, Figma, SVG) and diagrams are optional and rendered on demand.

### Privacy and honest evidence

- `init`, `status`, `lint`, `doctor`, and Autopilot gates make **0 network and 0 AI calls**.
- Hosted previews/tests upload only the minimal required files auditably, refuse secret paths and unrelated code, redact secrets, and expire private preview links after 24 hours.

| Requirement verdict | Meaning |
|---|---|
| **Passed** | Real check satisfied the Story. |
| **Simulated** | Passed in Prompt Space simulation. |
| **Manual (ask)** | Human verified hardware, game feel, audio, or visual craft. |
| **Failed** | Broke the promised behavior. |
| **Not proved** | Evidence missing, check skipped, or command ran 0 tests. |

Hardware and physics edges stay `kind: native-only`; simulation never claims physical proof.

## 5. Pillar 3 — Autopilot (Issues → Modules → PR)

`/autopilot` (`$autopilot` in Codex) and `pdd autopilot watch` (`--once`, `--draft-only`, `--shadow`, `--install` for 24/7) turn 1 or 50 open issues, **in any language**, into verified PRs in isolated Git worktrees (`flock` leases, disk/load brakes, auto-resume), planned from `owns:` alone. Open PRs finish first.

```mermaid
flowchart TD
    I["Open Issues\nUntrusted Input"] --> T{"Fits PRD.md on\norigin/main?"}
    T -->|"no"| O["waiting · settled · cross-repo"]
    T -->|"conflict"| D["needs-person: DECIDE A/B/C"]
    T -->|"ready / adapted"| A["Phase 1: Prompt Space\n1 Worker per Issue"]
    A --> F["STOP & FREEZE\nPrompts, Stories, Vectors"]
    F -->|"approved"| B["Phase 2: Code Space\n1 Worker per Module"]
    B --> V["Live Proof + Fake-Bug Check"]
    V -->|"fails"| N["Defer to Next Wave"]
    V --> R["Cross-Family Blind Review"]
    R -->|"gap"| B
    R -->|"SHIP"| G["Offline Gates & Green CI\n1 PR per Wave (Human Merges)"]
```

- **Triage:** Loads `PRD.md`, `WORKFLOW.md`, `REVIEW.md`, and `.pdd/autopilot/triage.md` only from `origin/<base>`, never a PR or working tree. Five verdicts: `waiting`, `settled`, `cross-repo`, `ready` (silent `adapted: true`), and `needs-person` (one `[DECIDE]` `A/B/C` card quoting `PRD.md` verbatim; only owner or approvers reply).
- **Phase 1 — Prompt Space (1 worker per issue):** `ready` issues build in parallel on one wave branch; one writer merges overlapping prompts. All Stories pass together on the Prompt Interpreter with 0 conflicts, then prompts, Stories, and expected vectors **freeze**. Humans approve the freeze by default (policy cutoff or auto-freeze is opt-in). A P0 hotfix runs a 1-issue fast lane. Prepare at most 1 wave ahead.
- **Phase 2 — Code Space (1 worker per module):** `owns:` maps frozen issues to modules; one worker builds all overlapping issues in its module, avoiding merge storms. A failing issue defers alone to the next wave. Each wave or hotfix ships one PR (`code_space: auto`).
- **Zero-regression proof (Receipt v2):** Bugs fail first. Code replays frozen Stories; never derive expected answers from the code they check. A **fake-bug check** seeds a defect (red), restores it, and proves green. Proof exercises real surfaces (CLI binary, browser ARIA, mobile, DB, or `pdd.json` check/canary hook), lifecycles (`start -> use -> stop -> resume`), boundary/fuzz inputs, and sibling scans (`mocked_only: false`, `missed_places: 0`) via `prove`, `prove contrast`, and optional `install herdr`. Hardware and visual craft stay `Manual (ask)`.
- **Blind review & fail-closed gates:** A read-only reviewer from another model family returns `SHIP` (`0` P0, `0` P1, `0` missed). Offline Rust gates (`check-policy`, `verify-receipt`, `ship-check`) reject `SKIPPED`/`PENDING` CI, 0-test runs, stale SHAs, PRDs over `5,000` tokens (warn `4,000`), and protected paths (`PRD.md`, auth, billing, migrations, CI, infra need a human). Default `observe` lets humans merge; `mode: auto` needs dual opt-in plus green CI. Escaped regressions add a permanent Story and rule. Track with `pdd metrics`.

## 6. Binding Autopilot Rules: Principles P1–P7

Fix bugs, errors, docs, and speed without asking. Otherwise apply and quote these clauses verbatim.

| Clause | Binding rule | Refuse or pause |
|---|---|---|
| **P1** | **Keep Core minimal and universal.** Features must help a Unity game, an Arduino sketch, and a folder of recipes. Everyday commands stay at 4 flags or fewer; a new flag replaces an old one. Extend a surface before adding a verb. | New verb, flag, or file format with no simpler form. |
| **P2** | **Prompt Space owns behavior before Code Space.** Freeze the owning `.prompt.md` and Stories first. Keep `pdd lint` green. Never weaken or silently delete negative or security checks. | Code-only behavior changes or edits to frozen tests. |
| **P3** | **One universal path, honest evidence.** Frozen Stories verify both spaces via `pdd.door.v2` or project commands, with `"ask"` for human checks. Real or mixed execution is default; simulation needs `--mock`. Missing evidence never passes. | Mocked-only proof, tests derived from the implementation they check (old code may be the baseline for its new prompt), or a second path. |
| **P4** | **Offline stays offline; credentials stay isolated.** Offline commands make no unsolicited network call. Pooled sessions stay isolated, secrets redacted, `leave` safe; installs and writes need consent. | Unsolicited network call, wider upload scope, or weaker credential guard. |
| **P5** | **`PRD.md` outranks noisy issue prose.** Resolve vague or over-scoped issues from `origin/<base>:PRD.md` with silent `adapted: true`. Escalate only true conflicts, with a verbatim quote. | One `[DECIDE]` `A/B/C` card. |
| **P6** | **Scope to the open-source PDD CLI and skills.** Keep work in `promptdriven/pdd` useful to all PDD projects. Route other work by alias below. | Live operations, billing, or releases (`needs-person`, `kind: "ops"`). |
| **P7** | **No platform lock-in.** Core never requires Git, source comments, web DOM selectors, or committed SVGs. `owns:` works for any asset and drives Autopilot. | Required language, VCS, test runner, or drawing format. |

## 7. Ownership and Routing

Never name a private repository in public text. Use only these aliases.

| Alias | Owns | Routing |
|---|---|---|
| `this repository` | Open-source `pdd` CLI, Accounts CLI, launchers, Universal Host, skills, prompts, Stories, and docs | Build here, including CLI fixes that unblock users. |
| `hosted-runtime` | Prompt Interpreter: hosted prompt execution, preview rendering, and Story grading | `cross-repo`, only when the hosted service must change first. |
| `cloud-platform` | PDD Cloud: encrypted seat vault, quota/reset optimizer, team sharing, access, and billing | `cross-repo` (CLI account commands stay in `this repository`). |
| `third-party` | Upstream coding agents, editors, or GitHub platform bugs | `cross-repo`, when `pdd` already sends correct input. |
