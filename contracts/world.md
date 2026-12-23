# PDD shared world

## Who writes what

| Key | What it holds | Writer | Readers | How it is written |
|---|---|---|---|---|
| cli_config | Local CLI settings and named coding agents ([CliConfig](cli.md#cliconfig)) | prompts/cli/agent-config.prompt.md | cli | Edited by the user in `~/.config/pdd/agents.json` and validated on read. |
| command_catalog | Public CLI routes and option specs ([CliCommandSpec](cli.md#clicommandspec)) | prompts/cli/command-catalog.prompt.md | cli | Compiled into `pdd-cli` and exported to `docs/cli.md`. |
| path_diagnostics | Active binary, competing installs, and login-shell PATH probe ([PathDiagnostic](cli.md#pathdiagnostic)) | prompts/cli/path-diagnostic.prompt.md | cli | Probed read-only by `pdd doctor`, `pdd setup`, and `pdd update`. |
| runtime_bindings | Active Prompt Interpreter sessions and Client JIT inventory bindings ([RuntimeBinding](cli.md#runtimebinding)) | prompts/cli/runtime-seam.prompt.md | cli, jit-host | Atomically updated when `pdd <PROMPT.md\|STORY\|.>`, `pdd test`, or `pdd jit` opens, caches, or stops a session. |
| account_pool | Local PDD Cloud account state, seats, leases, and cooldowns ([AccountPool](accounts.md#accountpool), [AccountSeat](accounts.md#accountseat), [SeatLease](accounts.md#seatlease), [CooldownWindow](accounts.md#cooldownwindow)) | prompts/cli/login-pool.prompt.md | cli | Atomically written (`0600`) to `~/.local/state/pdd/accounts-state.json` on lease, sync, rotate, or reauth updates. |
| agent_wrappers | Isolated `pdd codex`, `pdd claude`, and `pdd agy` launch configs ([AgentWrapperConfig](accounts.md#agentwrapperconfig)) | cli | cli | Written by `prompts/cli/pdd-agy.prompt.md`, `prompts/cli/pdd-codex.prompt.md`, and `prompts/cli/pdd-claude.prompt.md` to managed wrapper homes or ephemeral `agy` session metadata on wrapper launch. |
| skill_roots | Managed user skill roots and `.pdd-skill.json` markers ([SkillRoot](setup.md#skillroot)) | prompts/cli/skills-install.prompt.md | cli, skills | Atomically synced by `pdd setup`, `pdd update`, and once-per-version auto-sync; cleaned by `pdd uninstall`. |
| mcp_registrations | Coding-agent TOML/JSON MCP server entries for `pdd mcp` ([McpRegistration](setup.md#mcpregistration)) | prompts/cli/agent-mcp-setup.prompt.md | cli | Written after preview confirmation (or `--yes`) by `pdd setup` and stripped by `pdd uninstall`. |
| repo_instructions | Repository `AGENTS.md`/`CLAUDE.md` PDD block and `.gitattributes` SVG rule ([RepoInstructionBlock](setup.md#repoinstructionblock)) | prompts/cli/project-setup.prompt.md | cli | Created or refreshed between `<!-- pdd:start -->` and `<!-- pdd:end -->` by `pdd init` or interactive `pdd setup`. |
| install_state | Installed CLI version, custom skill dirs, companion tools, and release notice cache ([InstallState](setup.md#installstate)) | prompts/cli/install-kind.prompt.md | cli | Updated atomically under `~/.local/state/pdd/` on skill sync or 24-hour release check. |
| prompt_spines | Parsed `.prompt.md` I/O spines for offline lint and SVG cards ([PromptSpine](lint-and-prove.md#promptspine)) | prompts/cli/prompt-draw.prompt.md | cli | Derived deterministically from `prompts/**/*.prompt.md` during `pdd draw` and `pdd lint`. |
| scenarios | Authored Short JSON and compiled Story scenarios ([ScenarioSpec](lint-and-prove.md#scenariospec)) | prompts/cli/scenario-compile.prompt.md | cli, jit-host | Compiled in memory during `pdd lint`/`pdd test` or written by `pdd vector export --write`. |
| verify_paths | Repository `pdd.json` verification recipes and proof receipts ([VerifyPath](lint-and-prove.md#verifypath), [ProveReceipt](lint-and-prove.md#provereceipt)) | prompts/cli/prove.prompt.md | cli | Read from `pdd.json` (merge-base by default, or working tree under `--trust-worktree`) and emitted as `pdd.prove.v2` receipts. |
| verification_records | Repository verification evidence ([VerificationRecord](verification-records.md#verificationrecord)) | prompts/cli/verification-records.prompt.md | cli | Saved atomically under `.pdd/records/` after a passing check. |

## Contract files

- [CLI, command catalog, and runtime bindings](cli.md)
  - Records: [CliConfig](cli.md#cliconfig), [CliCommandSpec](cli.md#clicommandspec), [PathDiagnostic](cli.md#pathdiagnostic), [RuntimeBinding](cli.md#runtimebinding)
  - Messages: [CliInvocation](cli.md#cliinvocation), [CliOutput](cli.md#clioutput), [HelpTopic](cli.md#helptopic), [InterpreterVersionInfo](cli.md#interpreterversioninfo)
- [Cloud accounts, seat leases, and agent wrappers](accounts.md)
  - Records: [AccountPool](accounts.md#accountpool), [AccountSeat](accounts.md#accountseat), [SeatLease](accounts.md#seatlease), [CooldownWindow](accounts.md#cooldownwindow), [AgentWrapperConfig](accounts.md#agentwrapperconfig)
  - Messages: [LeaseRequest](accounts.md#leaserequest), [LeaseResponse](accounts.md#leaseresponse), [SeatVisibilityReport](accounts.md#seatvisibilityreport), [UsageLimitWindow](accounts.md#usagelimitwindow)
- [Machine setup, skills, MCP registration, and host doctor](setup.md)
  - Records: [SkillRoot](setup.md#skillroot), [McpRegistration](setup.md#mcpregistration), [RepoInstructionBlock](setup.md#repoinstructionblock), [InstallState](setup.md#installstate)
  - Messages: [PrerequisiteProbe](setup.md#prerequisiteprobe), [SetupPlan](setup.md#setupplan), [DoctorReport](setup.md#doctorreport), [UninstallPlan](setup.md#uninstallplan)
- [Offline lint, SVG prompt cards, scenarios, screen comparison, and stateless proofs](lint-and-prove.md)
  - Records: [PromptSpine](lint-and-prove.md#promptspine), [ScenarioSpec](lint-and-prove.md#scenariospec), [VerifyPath](lint-and-prove.md#verifypath), [ProveReceipt](lint-and-prove.md#provereceipt)
  - Messages: [LintFinding](lint-and-prove.md#lintfinding), [PromptCardSvg](lint-and-prove.md#promptcardsvg), [ScreenCompareResult](lint-and-prove.md#screencompareresult), [ArchGraphSnapshot](lint-and-prove.md#archgraphsnapshot), [SlicePlan](lint-and-prove.md#sliceplan)
- [Verification records and staleness](verification-records.md)
  - Records: [VerificationRecord](verification-records.md#verificationrecord), [VerificationSnapshot](verification-records.md#verificationsnapshot)
  - Messages: [StalenessWarning](verification-records.md#stalenesswarning)
