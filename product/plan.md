# PDD: plan

Through: code

## Boundaries

| From | To | What crosses | Contract |
|---|---|---|---|
| terminal caller | cli | CLI arguments, parsed routes, help topics, and process exit results (`cli/interpreter-version.runDetailedVersion`) | [CliInvocation](../contracts/cli.md#cliinvocation), [CliOutput](../contracts/cli.md#clioutput), [HelpTopic](../contracts/cli.md#helptopic), [CliConfig](../contracts/cli.md#cliconfig), [CliCommandSpec](../contracts/cli.md#clicommandspec), [PathDiagnostic](../contracts/cli.md#pathdiagnostic) |
| cli | hosted prompt interpreter | HTTPS `pdd run` previews, `pdd test` Checks, `GET /v1/version`, and PDD Cloud seat lease requests (`PDD_RUNTIME_URL`) | [RuntimeBinding](../contracts/cli.md#runtimebinding), [InterpreterVersionInfo](../contracts/cli.md#interpreterversioninfo), [LeaseRequest](../contracts/accounts.md#leaserequest), [LeaseResponse](../contracts/accounts.md#leaseresponse) |
| coding agents | cli | Stdio MCP `try_open`, `try_state`, `try_run`, `try_observe`, `try_check`, and `try_save_case` calls over `pdd mcp` | [RuntimeBinding](../contracts/cli.md#runtimebinding), [McpRegistration](../contracts/setup.md#mcpregistration) |
| cli | jit-host | `runtime-jit/bridge.mjs` stdio JSON commands (`status`, `compile`, `invalidate`, `test`) for local Client JIT execution | [RuntimeBinding](../contracts/cli.md#runtimebinding), [ScenarioSpec](../contracts/lint-and-prove.md#scenariospec) |
| cli | skills | Bundled `/pdd` and `/autopilot` skill sync, marker checks, retired skill cleanup, and uninstall previews | [SkillRoot](../contracts/setup.md#skillroot), [InstallState](../contracts/setup.md#installstate), [SetupPlan](../contracts/setup.md#setupplan), [UninstallPlan](../contracts/setup.md#uninstallplan) |
| cli | coding agents | Per-agent MCP config writes, host diagnostics, and isolated `pdd codex`, `pdd claude`, and `pdd agy` seat launches | [McpRegistration](../contracts/setup.md#mcpregistration), [PrerequisiteProbe](../contracts/setup.md#prerequisiteprobe), [DoctorReport](../contracts/setup.md#doctorreport), [RepoInstructionBlock](../contracts/setup.md#repoinstructionblock), [AgentWrapperConfig](../contracts/accounts.md#agentwrapperconfig), [SeatVisibilityReport](../contracts/accounts.md#seatvisibilityreport), [UsageLimitWindow](../contracts/accounts.md#usagelimitwindow) |
| cli | autopilot | `pdd autopilot` subcommand dispatch and `pdd metrics` ledger, workflow, and claim reads (`autopilot/cli-and-ledger.append_ledger_entry`, `autopilot/workflow-loader.validate_workflow_config`) | [WorkflowConfig](../contracts/autopilot.md#workflowconfig), [LedgerEntry](../contracts/autopilot.md#ledgerentry), [BreakerState](../contracts/autopilot.md#breakerstate) |
| autopilot | cli | Cloud seat leases, deterministic `pdd prove` verification, Story lint, offline graph/card checks, and live machine headroom (`autopilot/verify-gate.run_verify_gate`, `autopilot/parallel-scheduler.evaluate_machine_headroom`) | [AccountPool](../contracts/accounts.md#accountpool), [AccountSeat](../contracts/accounts.md#accountseat), [SeatLease](../contracts/accounts.md#seatlease), [CooldownWindow](../contracts/accounts.md#cooldownwindow), [LeaseRequest](../contracts/accounts.md#leaserequest), [PromptSpine](../contracts/lint-and-prove.md#promptspine), [VerifyPath](../contracts/lint-and-prove.md#verifypath), [ProveReceipt](../contracts/lint-and-prove.md#provereceipt), [LintFinding](../contracts/lint-and-prove.md#lintfinding), [PromptCardSvg](../contracts/lint-and-prove.md#promptcardsvg), [ScreenCompareResult](../contracts/lint-and-prove.md#screencompareresult), [ArchGraphSnapshot](../contracts/lint-and-prove.md#archgraphsnapshot), [MachineHeadroom](../contracts/autopilot.md#machineheadroom) |
| autopilot | github | Trusted `origin/<base>` `WORKFLOW.md` fetch, `pdd:working` claim leases, GraphQL blocked-by links, CI check inspection, and merge queue mutations (`autopilot/claims-and-trust.claim_issue`, `autopilot/merge-and-protected-gate.execute_merge_gate`) | [IssueClaim](../contracts/autopilot.md#issueclaim), [MergeGateDecision](../contracts/autopilot.md#mergegatedecision), [BreakerState](../contracts/autopilot.md#breakerstate) |
| autopilot | coding agents | Bounded child stage turns (`SOLVE`, `BREAK-IT`, `REVIEW`, `BACKLOG-PLANNER`, `INVESTIGATE`) in isolated worktrees (`autopilot/workspace-runner.run_stage_in_worktree`, `autopilot/providers.run_provider`) | [WorkspaceRun](../contracts/autopilot.md#workspacerun), [VerifyGateResult](../contracts/autopilot.md#verifygateresult) |

Never crosses: Autopilot never reads `WORKFLOW.md` or `.pdd/autopilot/` playbooks from open PR heads or uncommitted files; Client JIT never executes a `runtime-jit/` folder inside the target repository; `pdd setup`, `pdd uninstall`, and agent wrappers never mutate personal `~/.codex`, `~/.claude`, or Antigravity user data; `pdd accounts` never spends usage-reset credits automatically.

## Runs

| Run | Part | Slice | Stories | Needs | Shared surfaces |
|---|---|---|---|---|---|
| R1-cli | cli | 1 | S04, S07, S08, S16 | plan PR | autopilot |
| R2-accounts | cli | 1 | S11, S12 | R1-cli | autopilot |
| R3-setup | cli, skills | 1 | S01, S02, S03 | R1-cli | skills |
| R4-lint-prove | cli | 1 | S05, S06, S08, S10 | R1-cli | autopilot |
| R5-autopilot | autopilot | 2 | S13, S14, S15 | R1-cli, R2-accounts, R4-lint-prove | cli |
| R6-jit-host | jit-host | 2 | S09 | R1-cli, R4-lint-prove | cli |
| R7-journeys | all | 3 | J1, J2, J3, J4 | R1-cli, R2-accounts, R3-setup, R4-lint-prove, R5-autopilot, R6-jit-host | all |

## Prompts

### `crates/pdd-infra` (part: `cli`)
- `prompts/cli/secret-redaction.prompt.md` — shared secret redaction and bounded teaching diagnostics
- `prompts/cli/github-calls.prompt.md` — GitHub API call counting, budgets, and conditional reads
- `prompts/cli/machine-resources.prompt.md` — host RAM, disk, and CPU load observations

### `crates/pdd-cli` and `bin/` (part: `cli`)
- `prompts/cli/bin-entry.prompt.md` — npm/PyPI binary launchers (`bin/launcher.mjs`, `bin/pdd.mjs`, `bin/pdd-codex.mjs`, `bin/pdd-claude.mjs`, `bin/pdd-agy.mjs`)
- `prompts/cli/pdd-cli.prompt.md` — top-level CLI dispatcher, post-command skill sync, and release notices
- `prompts/cli/command-catalog.prompt.md` — canonical CLI command catalog, help text, and `docs/cli.md` export
- `prompts/cli/argument-parser.prompt.md` — strict CLI argument parser and retired command refusals
- `prompts/cli/public-boundary.prompt.md` — local authoring-kit command boundary
- `prompts/cli/completion.prompt.md` — bash and zsh shell completion generator
- `prompts/cli/agent-config.prompt.md` — `~/.config/pdd/agents.json` named local agent configuration
- `prompts/cli/agent-adapters.prompt.md` — own-agent adapters for Codex, Claude Code, Gemini, and Antigravity
- `prompts/cli/interpreter-version.prompt.md` — `pdd -VV` bounded `/v1/version` metadata check
- `prompts/cli/status.prompt.md` — offline `pdd status`, `--files`, and `--changed` inspection

### `crates/pdd-core` (part: `cli`)
- `prompts/cli/arch-graph.prompt.md` — deterministic `pdd.arch-graph.v1` repository architecture graph
- `prompts/cli/contract-markdown-sections.prompt.md` — Markdown contract `#section` heading extraction
- `prompts/cli/referenced-contract-cap.prompt.md` — 64 KiB referenced contract closure cap
- `prompts/cli/prose-operations.prompt.md` — prose operation discovery
- `prompts/cli/file-owner.prompt.md` — `pdd owner` lookup from `// Prompt:` headers and `pdd-bindings.json`
- `prompts/cli/changed-map.prompt.md` — changed-file ownership and symbol map
- `prompts/cli/scenario-compile.prompt.md` — Short JSON (`pdd.scenario.short.v1`) to `program-scenario.v1` compiler
- `prompts/cli/scenario-hygiene.prompt.md` — scenario step-count and size hygiene checks
- `prompts/cli/test-selection.prompt.md` — Story and affected dependency-graph test selection
- `prompts/cli/test-ergonomics.prompt.md` — `--lf`, batch recovery, and single-scenario targeting rules

### `crates/pdd-draw` (part: `cli`)
- `prompts/cli/prompt-draw.prompt.md` — offline deterministic `<stem>.prompt.svg` card renderer and `--check` freshness verifier

### `crates/pdd-lint` (part: `cli`)
- `prompts/cli/repo-hygiene-lint.prompt.md` — offline repository hygiene, dependency, contract anchor, and boundary lint
- `prompts/cli/story-lint.prompt.md` — Story structure and acceptance criteria lint
- `prompts/cli/svg-layout.prompt.md` — `.ui.svg` layout and structural safety lint
- `prompts/cli/screen-design-check.prompt.md` — screen design preservation checks
- `prompts/cli/screen-compare.prompt.md` — headless Chrome/Chromium CDP `pdd test --screen` comparison
- `prompts/cli/ai-lint.prompt.md` — adaptive read-only `pdd lint --ai` engine with second-eyes quote verification
- `prompts/cli/vector-export.prompt.md` — offline `pdd vector export` for formal vectors and Quint ITF traces

### `crates/pdd-prove` (part: `cli`)
- `prompts/cli/prove.prompt.md` — stateless diff-scoped `pdd prove` verification and isolated base-vs-head bug-contrast runner
- `prompts/cli/formal-verify.prompt.md` — language-agnostic code-bound formal verification rules

### `crates/pdd-setup` and `skills/` (parts: `cli`, `skills`)
- `prompts/cli/skills-install.prompt.md` — laptop-wide `/pdd` and `/autopilot` skill sync, marker checks, and retired cleanup
- `prompts/cli/agent-mcp-setup.prompt.md` — per-agent `pdd mcp` TOML/JSON registration and preview
- `prompts/cli/project-setup.prompt.md` — `pdd init` and interactive `pdd setup` repo instruction block (`AGENTS.md`, `CLAUDE.md`, `.gitattributes`)
- `prompts/cli/install-kind.prompt.md` — global npm, Volta, uv, pipx, pip, Cargo, and standalone binary detection
- `prompts/cli/path-diagnostic.prompt.md` — host `PATH`, competing install, and login-shell split diagnostics
- `prompts/cli/doctor.prompt.md` — read-only `pdd doctor` host health check (`pdd.doctor.v1`)
- `prompts/cli/release-notice.prompt.md` — 24-hour cached npm release notice
- `prompts/cli/cli-update.prompt.md` — `pdd update` across npm, Volta, uv tool, and pipx

### `crates/pdd-runtime` (part: `cli`)
- `prompts/cli/runtime-seam.prompt.md` — Prompt Interpreter HTTPS client (`PDD_RUNTIME_URL`), `pdd run`, `pdd test`, and stdio `pdd mcp` server
- `prompts/cli/code-binding.prompt.md` — declared CLI, HTTP, and MCP code target binding resolver
- `prompts/cli/code-checks.prompt.md` — local code target check evaluator
- `prompts/cli/code-transports.prompt.md` — language-agnostic CLI, HTTP, and MCP code transports
- `prompts/cli/compiled-test.prompt.md` — `pdd test --target code` compiled Story test runner
- `prompts/cli/target-both.prompt.md` — `pdd test --target both` code-vs-interpreter parity runner
- `prompts/cli/blind-build.prompt.md` — `pdd test --blind-build` fresh-agent independent build comparison
- `prompts/cli/client-jit-cli.prompt.md` — `pdd jit` and `pdd test --jit` Rust CLI bridge to `runtime-jit/bridge.mjs`

### `runtime-jit/` (part: `jit-host`)
- `prompts/cli/client-jit-host.prompt.md` (`kind: native-only`) — `Node.js >= 22.16.0` + Python `sim-ast` sandbox, SQLite artifact inventory, and `runtime-jit/bridge.mjs`

### `crates/pdd-accounts` (part: `cli`)
- `prompts/cli/login-pool.prompt.md` — PDD Cloud account leasing, cooldowns, rotation, and `~/.local/state/pdd/accounts-state.json`
- `prompts/cli/accounts-cli.prompt.md` — `pdd accounts` subcommands (enroll, import, list, show, use, next, reset, share, audit)
- `prompts/cli/codex-limits.prompt.md` — bounded stdio JSON-RPC Codex 5-hour and weekly quota window reader
- `prompts/cli/codex-seat-visibility.prompt.md` — active seat visibility banner and machine-output suppression
- `prompts/cli/pdd-codex.prompt.md` — isolated `pdd-codex` launcher and mid-session quota rotation
- `prompts/cli/pdd-claude.prompt.md` — isolated `pdd-claude` launcher and gateway configuration
- `prompts/cli/pdd-agy.prompt.md` (`kind: native-only`) — isolated `pdd-agy` Antigravity launcher, `--account LABEL` pinning, and loopback proxy

### `crates/pdd-metrics` (part: `cli`)
- `prompts/cli/metrics-model.prompt.md` — Autopilot issue/PR throughput, merge conversion, and regression model
- `prompts/cli/metrics-command.prompt.md` — `pdd metrics` CLI window aggregation and Markdown/JSON reporting

### `crates/pdd-autopilot` (part: `autopilot`)
- `prompts/autopilot/workflow-loader.prompt.md` — trusted `origin/<base>` `WORKFLOW.md` YAML parser and bundled playbook ejector
- `prompts/autopilot/claims-and-trust.prompt.md` — collaborator trust filtering, `pdd:working` claim leases, and native blocked-by ordering
- `prompts/autopilot/providers.prompt.md` — pluggable coding-agent provider invocation and output parsing
- `prompts/autopilot/account-pool-adapter.prompt.md` — Cloud seat lease acquisition and quota-cooling release for Autopilot stages
- `prompts/autopilot/secret-redaction.prompt.md` — outbound secret scrubbing for workpads, comments, and JSONL ledgers
- `prompts/autopilot/workspace-runner.prompt.md` — isolated git worktree lifecycle, scrubbed child env, and bounded stage execution
- `prompts/autopilot/parallel-scheduler.prompt.md` — machine-headroom concurrency guard, active worker registry, and file-conflict checks
- `prompts/autopilot/verify-gate.prompt.md` — deterministic pre-merge `pdd prove` verification and untrusted-script hold gate
- `prompts/autopilot/merge-and-protected-gate.prompt.md` — protected-path guard, exact-SHA receipt matching, CI check inspection, and merge execution
- `prompts/autopilot/post-merge-breaker.prompt.md` — fail-closed post-merge base-CI and revert circuit breaker
- `prompts/autopilot/cli-and-ledger.prompt.md` — `pdd autopilot` subcommands, GitHub workpad comments, and append-only JSONL ledger

### Startup, persistence, and wiring
- **Entrypoints:** Native Rust binaries `pdd` (`crates/pdd-cli`), `pdd-codex`, `pdd-claude`, and `pdd-agy` (`crates/pdd-accounts`), fronted by `bin/launcher.mjs` (`Node.js >= 22.16.0`) in npm installs; `pdd mcp` serves Prompt Interpreter `try_*` tools over stdio; `pdd jit` and `pdd test --jit` spawn packaged `runtime-jit/bridge.mjs` over stdio JSON; `pdd autopilot start/tick` runs directly inside a Git clone.
- **Persistence ownership:** Every persisted state key has one single writer declared in [contracts/world.md](../contracts/world.md) across `~/.local/state/pdd/` (`accounts-state.json`, `client-jit/inventory.sqlite`, `autopilot/{breaker,ledger,workers}/`), `~/.config/pdd/agents.json`, user skill roots, and Git repository files.
- **Auth, trust, and clock perimeters:** Hosted Prompt Interpreter and PDD Cloud calls authenticate exclusively with the caller's `gh auth token` (`GH_TOKEN`/`GITHUB_TOKEN`) against validated `PDD_RUNTIME_URL`; Autopilot reads `WORKFLOW.md` and playbooks only from `origin/<base>`; all leases, cooldowns, and ledger timestamps use host UTC clocks with bounded skew validation.
- **Verification commands:** `npm test` (public full suite: `cargo test --locked --workspace`, `npm run test:tooling`, Client JIT host tests), `pdd lint`, `pdd draw --check prompts/`, and `pdd prove --base origin/main`.
