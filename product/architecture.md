# PDD architecture

## System overview

PDD is a headless Rust CLI workspace (`11` crates) paired with thin npm/PyPI launchers (`bin/`), an opt-in local Client JIT host (`runtime-jit/` on `Node.js >= 22.16.0` + Python), and bundled `/pdd` and `/autopilot` agent skills (`skills/`). Offline authoring checks (`pdd lint`, `pdd draw`, `pdd prove`, `pdd status`, `pdd doctor`) run entirely on the developer's machine with zero AI calls, while live Run previews, Story Checks, and multi-seat Cloud account leasing dial the hosted Prompt Interpreter and PDD Cloud over HTTPS with the caller's `gh` token. Coding agents (Codex, Claude Code, Gemini, and Antigravity) read installed skills, invoke `pdd mcp` over stdio, and launch in isolated seat homes via `pdd codex`, `pdd claude`, and `pdd agy`.

```mermaid
flowchart LR
    cli["CLI & Launchers (pdd-cli, bin)"]
    check["Lint, Draw & Prove (pdd-core, pdd-lint, pdd-draw, pdd-prove, pdd-infra)"]
    setup["Setup & Skills (pdd-setup, skills)"]
    accounts["Cloud Accounts (pdd-accounts)"]
    runtime["Runtime Bridge (pdd-runtime)"]
    jit["Client JIT Host (runtime-jit)"]
    autopilot["Autopilot & Metrics (pdd-autopilot, pdd-metrics)"]
    repo[("Git Repository (prompts, contracts, stories, pdd.json)")]
    state[("Local PDD State (~/.local/state/pdd, SQLite, JSONL)")]
    interpreter(["Hosted Prompt Interpreter & PDD Cloud"])
    github(["GitHub API & CLI (gh)"])
    agents(["Coding Agents (Codex, Claude, Gemini, Antigravity)"])

    cli -->|"offline lint, cards & proofs"| check
    cli -->|"skills, MCP & doctor"| setup
    cli -->|"seat leases & wrappers"| accounts
    cli -->|"run, test & JIT dispatch"| runtime
    cli -->|"ticks & metrics"| autopilot
    check -->|"reads prompts & writes cards"| repo
    setup -->|"syncs /pdd & /autopilot skills & MCP"| agents
    setup -->|"writes AGENTS.md block"| repo
    accounts -->|"leases & syncs seats"| interpreter
    accounts -->|"launches isolated seats"| agents
    accounts -->|"persists pool state"| state
    runtime -->|"HTTPS run, test & /v1/version"| interpreter
    runtime -->|"spawns stdio JSON bridge"| jit
    jit -->|"caches validated artifacts"| state
    agents -->|"stdio MCP try_* calls"| runtime
    autopilot -->|"verifies worktrees"| check
    autopilot -->|"leases provider seats"| accounts
    autopilot -->|"runs bounded stage turns"| agents
    autopilot -->|"claims, PRs & merge gate"| github
    autopilot -->|"appends ledger & breaker"| state
```

## Parts

- **cli** (`crates/pdd-cli`, `crates/pdd-infra`, `crates/pdd-core`, `crates/pdd-draw`, `crates/pdd-lint`, `crates/pdd-setup`, `crates/pdd-prove`, `crates/pdd-runtime`, `crates/pdd-accounts`, `crates/pdd-metrics`, `bin/`) — headless CLI, offline verifiers, setup/doctor, Cloud account wrappers, metrics, and Prompt Interpreter/MCP bridge; owns [prompts/cli/](../prompts/cli/) and contracts [cli.md](../contracts/cli.md), [accounts.md](../contracts/accounts.md), [setup.md](../contracts/setup.md), [lint-and-prove.md](../contracts/lint-and-prove.md).
- **autopilot** (`crates/pdd-autopilot`) — headless unattended GitHub issue worker with base-ref trust, claim leases, isolated worktrees, verify/merge gates, parallel headroom guard, and post-merge circuit breaker; owns [prompts/autopilot/](../prompts/autopilot/) and [autopilot.md](../contracts/autopilot.md).
- **jit-host** (`runtime-jit/`) — headless local `Node.js >= 22.16.0` + Python `sim-ast` sandbox executing validated prompt artifacts with SQLite caching; specified by [client-jit-host.prompt.md](../prompts/cli/client-jit-host.prompt.md) and [cli.md](../contracts/cli.md#runtimebinding).
- **skills** (`skills/pdd/`, `skills/autopilot/`) — bundled `/pdd` and `/autopilot` workflow guides and playbooks embedded into `crates/pdd-setup`; governed by [skills-install.prompt.md](../prompts/cli/skills-install.prompt.md) and [setup.md](../contracts/setup.md#skillroot).

## Journeys

### J1 — Machine setup, skill sync, MCP registration, and repo init (Built)

```mermaid
sequenceDiagram
    actor Dev as Developer
    participant CLI as pdd setup / init / doctor
    participant Setup as pdd-setup
    participant Agents as Codex / Claude / Gemini / Antigravity
    participant Repo as Git Repository

    Dev->>CLI: pdd setup (or pdd doctor)
    CLI->>Setup: probe git, Node >= 22.16.0, gh, PATH, agents
    Setup->>Agents: sync /pdd & /autopilot skills + clean retired folders
    Setup->>Agents: preview & write pdd mcp config (y/N or --yes)
    Setup->>Repo: preview & apply AGENTS.md/CLAUDE.md block + .gitattributes ([Y/n])
    CLI-->>Dev: health summary and remediation hints
```

- `pdd setup` installs `/pdd` and `/autopilot` into user skill roots carrying `.pdd-skill.json` markers, skips duplicate Claude Code plugin installs, and never copies skills into the target repository.
- MCP registration previews per-agent TOML/JSON diffs (`--yes` applies to MCP only), while interactive Git worktrees offer a separate `[Y/n]` repository setup preview (`pdd init` runs it explicitly in scripts/CI).
- `pdd doctor` runs strictly read-only probes across prerequisites, competing installs, login-shell PATH splits, skills, MCP entries, and `gh` auth, exiting `0` when healthy and `1` on actionable issues.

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

- Prompt Space starts offline: `pdd lint` checks prompts, contract `#section` anchors, world-key writers, boundaries, and Story hygiene with zero AI calls, while `pdd draw` renders deterministic `<stem>.prompt.svg` cards.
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
- PDD never spends a usage-reset credit automatically; spending a credit requires explicit `pdd accounts reset LABEL --yes`.

### J4 — Unattended Autopilot solve, verify and merge gates, breaker, and metrics (Built)

```mermaid
sequenceDiagram
    actor Ops as Maintainer
    participant Auto as pdd autopilot / metrics
    participant GH as GitHub (origin/base, issues, PRs, CI)
    participant Pool as pdd-accounts & Headroom Guard
    participant Agent as Coding Agent (Isolated Worktree)
    participant Prove as pdd prove & Merge Gate

    Ops->>Auto: pdd autopilot start --mode observe|auto
    Auto->>GH: read WORKFLOW.md from origin/<base> & claim trusted issue
    Auto->>Pool: verify RAM/disk/CPU headroom & lease Cloud seat
    Auto->>Agent: run SOLVE / BREAK-IT / REVIEW in scrubbed worktree
    Auto->>Prove: run deterministic verify gate & protected-path merge gate
    Prove->>GH: open PR or enqueue/merge on exact verified head SHA
    Ops->>Auto: pdd metrics (reads redacted JSONL ledger & GitHub PRs)
```

- Autopilot loads `WORKFLOW.md` and `.pdd/autopilot/` playbooks exclusively from `origin/<base>`, filters issues and comments by collaborator trust, and coordinates claims via `<!-- pdd:claim ... -->` comments plus `pdd:working`.
- Parallel workers spawn only when live RAM, disk, CPU load, and file-conflict guards pass; every child runs inside a temporary git worktree with forbidden secret env vars stripped and outbound text redacted.
- Merging in `auto` mode requires deterministic `pdd prove` verification, break-testing, cross-family blind review, zero protected-path matches, green CI on the exact head SHA, and an inactive post-merge circuit breaker; `pdd metrics` aggregates ledger and GitHub outcomes.

## Design rules

- **Prompts are the source:** Every production module belongs to one owning `.prompt.md` via top-of-file `// Prompt:` headers; shared data shapes live once in `contracts/<topic>.md` under 64 KiB total referenced closure per prompt.
- **Single writer per world key:** Every persisted state key in [contracts/world.md](../contracts/world.md) has exactly one writing prompt; sibling parts cross only through declared boundaries in [product/plan.md](plan.md).
- **Offline tools stay offline:** `pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd doctor`, `pdd prove`, and `pdd test --jit --offline` never contact the network or an AI model.
- **One remote origin, zero embedded credentials:** Only `pdd test`, `pdd run`, `pdd -VV`, and `pdd mcp` call `PDD_RUNTIME_URL` using the caller's `gh` token; the package embeds zero credentials.
- **User profiles stay untouched:** `pdd setup`, `pdd update`, `pdd uninstall`, and Cloud account wrappers never mutate personal `~/.codex`, `~/.claude`, Antigravity data, non-PDD skills, or developer git checkout symlinks.
- **Fail-closed automation:** Autopilot ignores PR-branch workflow edits, refuses untrusted script execution without human review, holds protected paths, trips its circuit breaker on red base CI or reverts, and never auto-spends reset credits.
- **Isolated Client JIT host:** Client JIT runs only the packaged `runtime-jit/` host (or explicit `PDD_JIT_BRIDGE_PATH`) on `Node.js >= 22.16.0` + `python3`, never target-repo code, and retains only artifacts validated against approved cases.
