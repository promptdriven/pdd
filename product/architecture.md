# PDD architecture

## System overview

PDD pairs a headless 10-crate Rust CLI workspace (`crates/pdd-*`) and thin npm/PyPI launchers (`bin/`) with an opt-in local Client JIT host (`runtime-jit/` on `Node.js >= 22.16.0` + Python) and bundled skills (`skills/pdd/`, `skills/autopilot/`). Local checks (`pdd lint`, `pdd draw`, `pdd prove`, `pdd status`, `pdd autopilot`) run offline with zero AI calls; `pdd doctor` runs read-only host checks plus a bounded, unauthenticated strict-TLS Cloud Accounts probe with zero AI calls; and live previews, Checks, remote lint, and Cloud seat leases call the hosted Prompt Interpreter and PDD Cloud over HTTPS with the caller's `gh` token. Coding agents (Codex, Claude Code, Gemini, and Antigravity) read installed `/pdd` and `/autopilot` skills, call `pdd mcp` over stdio, and launch in isolated seat homes via `pdd codex`, `pdd claude`, and `pdd agy`. Autopilot defaults to native subagents and selects Herdr Mission-Control inside a live Herdr session.

```mermaid
flowchart LR
    cli["CLI & Launchers (pdd-cli, bin)"]
    check["Lint, Draw & Prove (pdd-core, pdd-lint, pdd-draw, pdd-prove, pdd-infra)"]
    setup["Setup & Skills (pdd-setup, skills/pdd, skills/autopilot)"]
    accounts["Cloud Accounts (pdd-accounts)"]
    metrics["Throughput Metrics (pdd-metrics)"]
    runtime["Runtime Bridge (pdd-runtime)"]
    jit["Client JIT Host (runtime-jit)"]
    repo[("Git Repository (prompts, contracts, stories, pdd.json)")]
    state[("Local PDD State (~/.local/state/pdd, SQLite, JSONL)")]
    interpreter(["Hosted Prompt Interpreter & PDD Cloud"])
    github(["GitHub API & CLI (gh)"])
    agents(["Coding Agents (Codex, Claude, Gemini, Antigravity + optional Herdr)"])

    cli -->|"offline lint, cards & proofs"| check
    cli -->|"skills, MCP, doctor & install herdr"| setup
    cli -->|"seat leases & wrappers"| accounts
    cli -->|"windowed throughput reports"| metrics
    cli -->|"run, test & JIT dispatch"| runtime
    check -->|"reads prompts & writes cards"| repo
    setup -->|"syncs /pdd & /autopilot skills & MCP"| agents
    setup -->|"writes AGENTS.md block"| repo
    accounts -->|"leases & syncs seats"| interpreter
    accounts -->|"launches isolated seats"| agents
    accounts -->|"persists pool state"| state
    metrics -->|"reads local ledgers"| state
    metrics -->|"reads PR, issue & revert history"| github
    runtime -->|"HTTPS run, test & /v1/version"| interpreter
    runtime -->|"spawns stdio JSON bridge"| jit
    jit -->|"caches validated artifacts"| state
    agents -->|"stdio MCP try_* & CLI checks"| runtime
    agents -->|"triage, PRs & origin/base reads"| github
```

## Parts

- **cli** (`crates/pdd-cli`, `crates/pdd-infra`, `crates/pdd-core`, `crates/pdd-draw`, `crates/pdd-lint`, `crates/pdd-setup`, `crates/pdd-prove`, `crates/pdd-runtime`, `crates/pdd-accounts`, `crates/pdd-metrics`, `bin/`) — headless 10-crate Rust CLI, offline verifiers, setup/doctor/`pdd install herdr`, Cloud account wrappers, lean `pdd autopilot` guide, throughput metrics, and Prompt Interpreter/MCP bridge; owns [prompts/cli/](../prompts/cli/) and contracts [cli.md](../contracts/cli.md), [accounts.md](../contracts/accounts.md), [setup.md](../contracts/setup.md), [lint-and-prove.md](../contracts/lint-and-prove.md).
- **jit-host** (`runtime-jit/`) — headless local `Node.js >= 22.16.0` + Python `sim-ast` sandbox executing validated prompt artifacts with SQLite caching; specified by [client-jit-host.prompt.md](../prompts/cli/client-jit-host.prompt.md) and [cli.md](../contracts/cli.md#runtimebinding).
- **skills** (`skills/pdd/`, `skills/autopilot/`) — bundled `/pdd` workflow reference guides and `/autopilot` issue-to-PR playbooks (native subagents with automatic Herdr Mission-Control selection inside a live Herdr session) embedded into `crates/pdd-setup`; governed by [skills-install.prompt.md](../prompts/cli/skills-install.prompt.md) and [setup.md](../contracts/setup.md#skillroot).

## Journeys

### J1 — Machine setup, skill sync, MCP registration, optional Herdr install, and repo init (Built)

```mermaid
sequenceDiagram
    actor Dev as Developer
    participant CLI as pdd setup / init / doctor / install
    participant Setup as pdd-setup
    participant Agents as Codex / Claude / Gemini / Antigravity
    participant Repo as Git Repository

    Dev->>CLI: pdd setup (optional: pdd install herdr)
    CLI->>Setup: probe git, Node >= 22.16.0, gh, PATH, agents
    Setup->>Agents: sync /pdd & /autopilot skills + clean retired folders
    Setup->>Agents: install missing tools & agents, preview & write pdd mcp config (y/N or --yes)
    Setup->>Repo: preview & apply AGENTS.md/CLAUDE.md block + .gitattributes ([Y/n])
    CLI-->>Dev: health summary and remediation hints
```

- `pdd setup` installs `/pdd` and `/autopilot` into user skill roots carrying `.pdd-skill.json` markers, skips duplicate Claude Code plugin installs, and never copies skills into the target repository.
- MCP registration previews per-agent TOML/JSON diffs (`--yes` answers every machine setup question, never the repository offer), while interactive Git worktrees offer a separate `[Y/n]` repository setup preview (`pdd init` runs it explicitly in scripts/CI).
- Setup ends with a `Next` block of exact commands for the steps that need a person (`gh auth login --web --git-protocol https --hostname github.com`, `pdd request-access --accept-terms --use-case personal` only after the person agrees to the Terms of Service, `pdd setup --prompt-space`, plus the recommended Codex or Claude Code install and PDD Cloud accounts) and the last line `Setup complete.` or `Setup incomplete: N steps left.`; the block tells an AI agent to run each step with the person, and `pdd doctor` lists the same steps.
- `pdd doctor` runs read-only host checks (including OS hosts-file overrides and a bounded unauthenticated strict-TLS Cloud Accounts reachability probe) exiting `0` when healthy and `1` on actionable issues; `pdd install herdr` installs Herdr Mission-Control for `/autopilot` orchestration.

### J2 — Author, lint, draw, Run preview, test, and prove (Built)

```mermaid
sequenceDiagram
    actor Dev as Developer / Coding Agent
    participant CLI as pdd lint / draw / run / test / prove
    participant Check as pdd-core / pdd-lint / pdd-draw / pdd-prove
    participant Runtime as pdd-runtime / jit-host
    participant Interp as Prompt Interpreter

    Dev->>CLI: pdd lint && pdd draw --check
    CLI->>Check: verify links, contract anchors, boundaries, SVG cards
    Dev->>CLI: pdd run <STORY> (or MCP try_open/try_run)
    CLI->>Runtime: bind workspace & open live Run session
    Runtime->>Interp: HTTPS Run / Check with gh token (or local --jit)
    Interp-->>Runtime: preview URL, step results & compile hints
    Dev->>CLI: pdd prove --base origin/main
    CLI->>Check: run diff lint, matched pdd.json checks & bug contrast
    CLI-->>Dev: pdd.prove.v2 receipt (Proved / Failed / Not proved)
```

- Prompt Space starts offline: `pdd lint` checks prompts, contract `#section` anchors, boundaries, and Story scenarios with zero AI calls, while `pdd draw` renders deterministic `<stem>.prompt.svg` cards.
- `pdd run` and `pdd mcp` preview prompts live on the Prompt Interpreter; `pdd test` checks Story scenarios against the interpreter, declared code (`--target code`/`both`), fresh blind builds, or local Client JIT artifacts (`--jit [--offline]`).
- After human approval and Code Space edits, `pdd prove` runs diff-scoped offline lint, matched `pdd.json` verification recipes, and isolated base-vs-head bug-contrast proofs returning a `pdd.prove.v2` receipt.

### J3 — Cloud account leasing and isolated agent wrappers (Built)

```mermaid
sequenceDiagram
    actor Dev as Developer
    participant Wrap as pdd codex / claude / agy
    participant Acct as pdd-accounts
    participant Cloud as PDD Cloud
    participant State as accounts-state.json & Isolated Home

    Dev->>Wrap: pdd codex / pdd claude / pdd agy [--account LABEL]
    Wrap->>Acct: build LeaseRequest (sticky seat, skip revoked/cooling)
    Acct->>Cloud: request or refresh seat lease
    Cloud-->>Acct: LeaseResponse (credentials, seat metadata, cooldowns)
    Acct->>State: write 0600 lease & materialize isolated home
    Wrap-->>Dev: launch native agent with seat visibility & quota rotation
```

- `pdd accounts` enrolls, imports, lists, shares, pauses, and audits Codex, Claude Code, and Antigravity (`agy`) seats while keeping `~/.codex`, `~/.claude`, and personal Antigravity profiles untouched.
- `pdd codex`, `pdd claude`, and `pdd agy` materialize credentials exclusively into PDD-managed isolated homes (or ephemeral `agy` session directories with localhost-only proxy) and rotate to the next ready seat on quota exhaustion.
- The CLI spends a usage-reset credit only for an explicit `pdd accounts reset LABEL --yes`. PDD Cloud may use one of a Codex seat by itself, until the owner sets the reset mode to `manual`.

### J4 — `/autopilot`, offline safety gates, and `pdd metrics` throughput reporting (Built)

```mermaid
sequenceDiagram
    actor Ops as Maintainer
    participant Agent as Coding Agent (/autopilot skill)
    participant GH as GitHub (origin/base, issues, PRs, CI)
    participant CLI as pdd lint / prove / accounts / metrics
    participant State as Local Run Store & Ledgers

    Ops->>Agent: /autopilot (or pdd autopilot for offline guide)
    Agent->>GH: git show origin/<base>:WORKFLOW.md & triage open issues
    Agent->>Agent: run Owners & blind Reviewers (native subagents or Herdr panes)
    Agent->>CLI: pdd lint && pdd prove --base origin/<base> in isolated worktrees
    Agent->>GH: open verified PR (merge only on dual mode: auto + cross-family SHIP)
    Ops->>CLI: pdd metrics --days 7
    CLI->>State: read local ledgers read-only
    CLI->>GH: read recent PR, issue & revert history
    CLI-->>Ops: daily/weekly throughput & merge conversion report
```

- `/autopilot` (`$autopilot` in Codex) runs directly inside the coding agent with zero extra daemon. It defaults to native subagents and selects Herdr Mission-Control inside a live Herdr session. It uses offline safety gates (`pdd autopilot check-policy|verify-receipt|ship-check`).
- `/autopilot` reads `WORKFLOW.md`, `REVIEW.md`, and `.pdd/autopilot/triage.md` exclusively from `origin/<base>`, fences one issue per isolated worktree, runs `pdd lint` and `pdd prove`, and merges only when both trusted repo config and personal profile permit `mode: auto` with a cross-family `SHIP` verdict on the exact head SHA.
- `pdd autopilot` prints an offline guide and routes the three stateless safety gates (`check-policy`, `verify-receipt`, `ship-check`) alongside `pdd install herdr` and `pdd metrics`; `pdd metrics` (`crates/pdd-metrics`) aggregates local ledgers and GitHub PR/issue/revert history across daily or weekly windows.

## Design rules

- **Prompts are the source:** Every production module belongs to one owning `.prompt.md` via top-of-file `// Prompt:` headers; shared data shapes live once in `contracts/<topic>.md` under 64 KiB total referenced closure per prompt.
- **Single writer per world key:** Every persisted state key in [contracts/world.md](../contracts/world.md) has exactly one writing prompt; sibling parts cross only through declared boundaries in [product/plan.md](plan.md).
- **Offline tools stay offline:** `pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd autopilot`, `pdd prove`, and `pdd test --jit --offline` never contact the network or an AI model. `pdd doctor` stays strictly read-only with zero AI calls, making only one bounded unauthenticated strict-TLS reachability probe to Cloud Accounts.
- **One remote origin, zero embedded credentials:** Only `pdd test`, `pdd lint --remote`, `pdd run`, `pdd -VV`, and `pdd mcp` call `PDD_RUNTIME_URL` using the caller's `gh` token; the package embeds zero credentials.
- **User profiles stay untouched:** `pdd setup`, `pdd update`, `pdd install herdr`, `pdd uninstall`, and Cloud account wrappers never mutate personal `~/.codex`, `~/.claude`, Antigravity data, non-PDD skills, or developer git checkout symlinks.
- **Autopilot with base-ref trust and stateless safety gates:** `/autopilot` runs inside the coding agent (selecting Herdr Mission-Control automatically inside a live Herdr session), reads repo policy strictly from `origin/<base>`, keeps untrusted issue/PR text as data, and enforces `pdd autopilot check-policy`, `verify-receipt`, and `ship-check` so `mode: observe` stays Founder-Inbox-only and `mode: auto` requires policy, exact-SHA receipt, cross-family `SHIP`, and green CI.
- **Isolated Client JIT host:** Client JIT runs only the packaged `runtime-jit/` host (or explicit `PDD_JIT_BRIDGE_PATH`) on `Node.js >= 22.16.0` + `python3`, never target-repo code, and retains only artifacts validated against approved cases.
