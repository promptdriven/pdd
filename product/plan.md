# PDD: plan

Through: code

## Boundaries

| From | To | What crosses | Contract |
|---|---|---|---|
| terminal caller | cli | CLI arguments, parsed routes, help topics, `pdd autopilot` offline guide, `pdd metrics` reports, and process exit results (`cli/interpreter-version.runDetailedVersion`, `cli/metrics-command.run_metrics_command`) | [CliInvocation](../contracts/cli.md#cliinvocation), [CliOutput](../contracts/cli.md#clioutput), [HelpTopic](../contracts/cli.md#helptopic), [CliConfig](../contracts/cli.md#cliconfig), [CliCommandSpec](../contracts/cli.md#clicommandspec), [PathDiagnostic](../contracts/cli.md#pathdiagnostic) |
| cli | hosted prompt interpreter | HTTPS `pdd run` previews, `pdd test` Checks, `pdd lint --remote`, `GET /v1/version`, and PDD Cloud seat lease requests (`PDD_RUNTIME_URL`) | [RuntimeBinding](../contracts/cli.md#runtimebinding), [InterpreterVersionInfo](../contracts/cli.md#interpreterversioninfo), [LeaseRequest](../contracts/accounts.md#leaserequest), [LeaseResponse](../contracts/accounts.md#leaseresponse) |
| coding agents | cli | Stdio MCP `try_open`, `try_state`, `try_run`, `try_observe`, `try_check`, and `try_save_case` calls over `pdd mcp`, plus offline `pdd lint`, `pdd draw`, `pdd prove`, `pdd status --slices`, `pdd accounts`, and `pdd metrics` calls | [RuntimeBinding](../contracts/cli.md#runtimebinding), [McpRegistration](../contracts/setup.md#mcpregistration), [PromptSpine](../contracts/lint-and-prove.md#promptspine), [ProveReceipt](../contracts/lint-and-prove.md#provereceipt), [LintFinding](../contracts/lint-and-prove.md#lintfinding), [PromptCardSvg](../contracts/lint-and-prove.md#promptcardsvg), [ScreenCompareResult](../contracts/lint-and-prove.md#screencompareresult), [ArchGraphSnapshot](../contracts/lint-and-prove.md#archgraphsnapshot), [SlicePlan](../contracts/lint-and-prove.md#sliceplan) |
| cli | jit-host | `runtime-jit/bridge.mjs` stdio JSON commands (`status`, `compile`, `invalidate`, `test`) for local Client JIT execution | [RuntimeBinding](../contracts/cli.md#runtimebinding), [ScenarioSpec](../contracts/lint-and-prove.md#scenariospec) |
| cli | skills | Bundled `/pdd` and `/autopilot` skill sync, marker checks, retired skill cleanup, and uninstall previews | [SkillRoot](../contracts/setup.md#skillroot), [InstallState](../contracts/setup.md#installstate), [SetupPlan](../contracts/setup.md#setupplan), [UninstallPlan](../contracts/setup.md#uninstallplan) |
| cli | coding agents | Per-agent MCP config writes, host diagnostics, optional `pdd install herdr`, and isolated `pdd codex`, `pdd claude`, and `pdd agy` seat launches | [McpRegistration](../contracts/setup.md#mcpregistration), [PrerequisiteProbe](../contracts/setup.md#prerequisiteprobe), [DoctorReport](../contracts/setup.md#doctorreport), [RepoInstructionBlock](../contracts/setup.md#repoinstructionblock), [AccountPool](../contracts/accounts.md#accountpool), [AccountSeat](../contracts/accounts.md#accountseat), [SeatLease](../contracts/accounts.md#seatlease), [CooldownWindow](../contracts/accounts.md#cooldownwindow), [AgentWrapperConfig](../contracts/accounts.md#agentwrapperconfig), [SeatVisibilityReport](../contracts/accounts.md#seatvisibilityreport), [UsageLimitWindow](../contracts/accounts.md#usagelimitwindow) |
| cli | github | Bounded `gh` token lookup, conditional API reads for `pdd metrics` PR/issue/revert history, and `pdd.json` merge-base verification | [VerifyPath](../contracts/lint-and-prove.md#verifypath), [CliOutput](../contracts/cli.md#clioutput) |

Never crosses: Client JIT never executes a `runtime-jit/` folder inside the target repository; `pdd setup`, `pdd uninstall`, and agent wrappers never mutate personal `~/.codex`, `~/.claude`, or Antigravity user data; the `pdd accounts` CLI never spends a usage-reset credit without an explicit command (PDD Cloud follows the reset mode of the seat); `/autopilot` never reads `PRD.md`, `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, or `product/plan.md` from PR heads or uncommitted files for policy/triage decisions, and `pdd autopilot check-policy` reads `PRD.md`, `WORKFLOW.md`, `.pdd/autopilot/triage.md`, and base `product/plan.md` strictly from `--base` (enforcing `PRD.md` and `product_plan_max_tokens` budgets on both base and PR diff commits).

## Product Decisions

Primary product direction, principles, and scope live in root `PRD.md` (outranking noisy issue prose, within `4,000` warn / `5,000` hard tokens). This plan owns module maps, part boundaries, and engineering delivery rules (within `product_plan_max_tokens`, default `6000`). New features align with `PRD.md` and `product/plan.md` and move through Prompt Space before Code Space.

1. **Fold capabilities into existing commands and flags over adding new top-level CLI verbs** (for example, `#3822` folded headless operation calls into `#4200` `pdd [run] --call`).
2. **Billing and usage dashboards belong on the web control plane (`promptdriven.ai`), not offline CLI estimators** (for example, `#4203` -> `#4206`).
3. **Delete dead or redundant code over keeping legacy compatibility shims** unless explicitly required for existing users.
4. **Prove every pull request on the real compiled binary or live surface (`BEFORE -> AFTER`)**; never accept mocked-only proof for CLI, runtime, or UI behavior.
5. **Never touch live deploys, releases, IAM/KMS, Stripe/billing production config, or usage-credit reset controls without explicit human authorization.**

### Autopilot approval and shipping

For settled behavior, trusted `code_space: auto` permits Code Space after Prompt Space checks and any repository-required approval. The default `code_space: on_demand` waits for human approval before implementing prompt or behavior changes. Pure code bugs stay within the existing contract and follow the repository's bug workflow. The owner reproduces the issue on the base, proves the fix on the real surface, and verifies that deliberately breaking it fails the check. A reviewer from a different model family must report zero P0 and P1 findings on the tested commit.

A feature with a product or UX decision starts with a one-page Prompt Space PR that references the issue and leads with two or three bold decision questions. Drawing, lint, and hosted Story checks pass before the owner pauses. An explicit approval from the repository owner for that prompt revision resumes the same PR into Code Space. A request for edits returns it to Prompt Space and requires fresh checks and approval. A new commit invalidates any approval for an earlier revision.

Protected paths may have prompts, tests, and proofs prepared for human review. The shipping gate always blocks automated merge and deployment of changes to those paths. For other changes, auto-merge requires the trusted repository policy and personal profile to opt in, an exact-commit receipt, and green CI.

Autopilot reclaims its idle clean pushed worktrees immediately after push and checks again before each worker launch. The next worker's disk is measured after reclaim and stops launches at `2 GB` free or less. High load reduces concurrency. Repository environment values come from trusted base policy and are passed to workers as literals.

## Runs

| Run | Part | Slice | Stories | Needs | Shared surfaces |
|---|---|---|---|---|---|
| R1-cli | cli | 1 | S04, S07, S08, S14 | plan PR | skills |
| R2-accounts | cli | 1 | S11, S12 | R1-cli | - |
| R3-setup | cli, skills | 1 | S01, S02, S03 | R1-cli | skills |
| R4-lint-prove | cli | 1 | S05, S06, S08, S10 | R1-cli | - |
| R5-jit-host | jit-host | 2 | S09 | R1-cli, R4-lint-prove | cli |
| R6-skills-autopilot | skills | 2 | S02, S13 | R3-setup, R4-lint-prove | cli |
| R7-journeys | all | 3 | J1, J2, J3, J4 | R1-cli, R2-accounts, R3-setup, R4-lint-prove, R5-jit-host, R6-skills-autopilot | all |

## Prompts

### `crates/pdd-infra` (part: `cli`)
- `prompts/cli/secret-redaction.prompt.md` — shared secret redaction and bounded teaching diagnostics
- `prompts/cli/github-calls.prompt.md` — GitHub repository names, origin URLs, and HTTP reply parsing
- `prompts/cli/infra-fs-safe.prompt.md` — bounded file reads, worktree overlays, and private state writes
- `prompts/cli/infra-subprocess.prompt.md` — local subprocess execution, executable lookup, and terminal I/O
- `prompts/cli/infra-git.prompt.md` — local Git queries and workspace file listing
- `prompts/cli/infra-glob-regex.prompt.md` — bounded pattern matchers and SHA-256 digests
- `prompts/cli/infra-path.prompt.md` — path rules and installed skill lookup
- `prompts/cli/infra-toml.prompt.md` — TOML to JSON value conversion

### `crates/pdd-cli`, `bin/`, and `python/` (part: `cli`)
- `prompts/cli/bin-entry.prompt.md` — npm binary launchers (`bin/launcher.mjs`, `bin/pdd.mjs`, `bin/pdd-codex.mjs`, `bin/pdd-claude.mjs`, `bin/pdd-agy.mjs`)
- `prompts/cli/python-launcher.prompt.md` — PyPI platform-wheel binary launcher
- `prompts/cli/pdd-cli.prompt.md` — top-level CLI dispatcher, `pdd autopilot` guide and safety-gate routing, post-command skill sync, and release notices
- `prompts/cli/autopilot-gates.prompt.md` — stateless offline `pdd autopilot check-policy`, `verify-receipt`, and `ship-check` safety gates
- `prompts/cli/autopilot-preflight.prompt.md` and `prompts/cli/autopilot-worker-host.prompt.md` — disk guard and local worktree reclaim
- `prompts/cli/command-catalog.prompt.md` — canonical CLI command catalog, help text, and `docs/cli.md` export
- `prompts/cli/argument-parser.prompt.md` — strict CLI argument parser and retired command refusals
- `prompts/cli/public-boundary.prompt.md` — public route records and terminal help rendering
- `prompts/cli/completion.prompt.md` — bash and zsh shell completion generator
- `prompts/cli/agent-config.prompt.md` — `~/.config/pdd/agents.json` named local agent configuration
- `prompts/cli/agent-adapters.prompt.md` — read-only review arguments, environment filtering, and JSON reply extraction
- `prompts/cli/interpreter-version.prompt.md` — `pdd -VV` bounded `/v1/version` metadata check
- `prompts/cli/status.prompt.md` — offline `pdd status`, `--files`, `--changed`, and `--slices` inspection

### `crates/pdd-core` (part: `cli`)
- `prompts/cli/arch-graph.prompt.md` — deterministic `pdd.arch-graph.v1` repository architecture graph
- `prompts/cli/contract-markdown-sections.prompt.md` — Markdown contract `#section` heading extraction
- `prompts/cli/referenced-contract-cap.prompt.md` — 64 KiB referenced contract closure cap
- `prompts/cli/prose-operations.prompt.md` — prose operation discovery
- `prompts/cli/file-owner.prompt.md` — `pdd owner` lookup from top-of-file owner lines
- `prompts/cli/owner-migrate.prompt.md` — `pdd migrate` moves prompt owners into file comments
- `prompts/cli/changed-map.prompt.md` — changed-file ownership and symbol map
- `prompts/cli/scenario-compile.prompt.md` — Short JSON (`pdd.scenario.short.v1`) to `program-scenario.v1` compiler
- `prompts/cli/lint-exit-status.prompt.md` — offline lint warning limits and exit status
- `prompts/cli/scenario-hygiene.prompt.md` — offline scenario admission checks
- `prompts/cli/runtime-upload-scope.prompt.md` — declarative fail-closed `pdd.json` hosted upload scoping (`runtime.root` and `runtime.upload_allowlist`)
- `prompts/cli/test-selection.prompt.md` — Story and affected dependency-graph test selection
- `prompts/cli/slice-plan.prompt.md` — offline `product/plan.md ## Runs` DAG wave planner and disjoint slice ownership validator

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

### `crates/pdd-setup` and `skills/` (parts: `cli`, `skills`)
- `prompts/cli/skills-install.prompt.md` — laptop-wide `/pdd` and `/autopilot` skill sync, marker checks, and retired cleanup
- `prompts/cli/agent-mcp-setup.prompt.md` — per-agent `pdd mcp` TOML/JSON registration and preview
- `prompts/cli/project-setup.prompt.md` — `pdd init` and interactive `pdd setup` repo instruction block (`AGENTS.md`, `CLAUDE.md`, `.gitattributes`)
- `prompts/cli/install-kind.prompt.md` — global npm, Volta, uv, pipx, pip, Cargo, and standalone binary detection
- `prompts/cli/path-diagnostic.prompt.md` — host `PATH`, competing install, and login-shell split diagnostics
- `prompts/cli/doctor.prompt.md` — read-only `pdd doctor` host health check (`pdd.doctor.v1`)
- `prompts/cli/release-notice.prompt.md` — 24-hour cached npm release notice
- `prompts/cli/cli-update.prompt.md` — `pdd update` across npm, Volta, uv tool, and pipx, plus companion tool installer `pdd install herdr` (`crates/pdd-setup/src/install/tool.rs`)

### `crates/pdd-runtime` (part: `cli`)
- `prompts/cli/runtime-seam.prompt.md` — Prompt Interpreter HTTPS client (`PDD_RUNTIME_URL`), `pdd run`, `pdd test`, and stdio `pdd mcp` server
- `prompts/cli/code-binding.prompt.md` — declared CLI, HTTP, and MCP code target binding resolver
- `prompts/cli/code-checks.prompt.md` — local code target check evaluator
- `prompts/cli/code-transports.prompt.md` — language-agnostic CLI, HTTP, and MCP code transports
- `prompts/cli/test-ergonomics.prompt.md` — targeted scenario criteria and authored-suite preflight
- `prompts/cli/compiled-test.prompt.md` — `pdd test --target code` compiled Story test runner
- `prompts/cli/target-both.prompt.md` — `pdd test --target both` code-vs-interpreter parity runner
- `prompts/cli/blind-build.prompt.md` — `pdd test --blind-build` fresh-agent independent build comparison
- `prompts/cli/client-jit-cli.prompt.md` — `pdd jit` and `pdd test --jit` Rust CLI bridge to `runtime-jit/bridge.mjs`

### Hosted runner in `runtime-jit/` (part: `cli`)
- `prompts/cli/hosted-embed.prompt.md` — Interpreter browser handoff, job context headers, and website closure status

### `runtime-jit/` (part: `jit-host`)
- `prompts/cli/client-jit-host.prompt.md` (`kind: native-only`) — `Node.js >= 22.16.0` + Python `sim-ast` sandbox, SQLite artifact inventory, and `runtime-jit/bridge.mjs`

### `crates/pdd-accounts` (part: `cli`)
- `prompts/cli/login-pool.prompt.md` — PDD Cloud account leasing, cooldowns, rotation, and `~/.local/state/pdd/accounts-state.json`
- `prompts/cli/accounts-cli.prompt.md` — `pdd accounts` subcommands (enroll, import, list, show, use, next, reset, share, audit)
- `prompts/cli/codex-limits.prompt.md` — bounded stdio JSON-RPC Codex 5-hour and weekly quota window reader
- `prompts/cli/codex-seat-visibility.prompt.md` — active seat visibility banner and machine-output suppression
- `prompts/cli/wrapper-native-parity.prompt.md` — Codex and Claude native-parity launch, environment, mirror, and OAuth enrollment policies
- `prompts/cli/pdd-codex.prompt.md` — isolated `pdd-codex` launcher and mid-session quota rotation
- `prompts/cli/pdd-claude.prompt.md` — isolated `pdd-claude` launcher and gateway configuration
- `prompts/cli/pdd-agy.prompt.md` (`kind: native-only`) — isolated `pdd-agy` Antigravity launcher, `--account LABEL` pinning, and loopback proxy

### `crates/pdd-metrics` (part: `cli`)
- `prompts/cli/metrics-model.prompt.md` — Autopilot issue/PR throughput, merge conversion, and regression model
- `prompts/cli/metrics-command.prompt.md` — `pdd metrics` CLI window aggregation and Markdown/JSON reporting

### Startup, persistence, and wiring
- **Entrypoints:** Native Rust binaries `pdd` (`crates/pdd-cli`), `pdd-codex`, `pdd-claude`, and `pdd-agy` (`crates/pdd-accounts`), fronted by `bin/launcher.mjs` (`Node.js >= 22.16.0`) in npm installs; `pdd mcp` serves Prompt Interpreter `try_*` tools over stdio; `pdd jit` and `pdd test --jit` spawn packaged `runtime-jit/bridge.mjs` over stdio JSON; `/autopilot` runs inside the user's coding agent, defaults to native subagents, and selects Herdr Mission-Control inside a live Herdr session.
- **Persistence ownership:** Every persisted state key has one single writer declared in [contracts/world.md](../contracts/world.md) across `~/.local/state/pdd/` (`accounts-state.json`, `client-jit/inventory.sqlite`), `~/.config/pdd/agents.json`, `~/.config/pdd/machine.json`, user skill roots, and Git repository files.
- **Auth, trust, and clock perimeters:** Hosted Prompt Interpreter and PDD Cloud calls authenticate exclusively with the caller's `gh auth token` (`GH_TOKEN`/`GITHUB_TOKEN`) against validated `PDD_RUNTIME_URL`; `/autopilot` reads `PRD.md`, `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, and `product/plan.md` strictly from `origin/<base>` and `pdd autopilot check-policy` reads `PRD.md`, `WORKFLOW.md`, `.pdd/autopilot/triage.md`, and base `product/plan.md` strictly from `--base` (plus modified `--diff-ref` `PRD.md` / `product/plan.md` to enforce token budgets); leases, cooldowns, and metrics windows use host UTC/IANA clocks.
- **Verification commands:** `npm test` (public full suite: `cargo test --locked --workspace`, `npm run test:tooling`, Client JIT host tests), `pdd lint`, `pdd draw --check prompts/`, and `pdd prove --base origin/main`.
