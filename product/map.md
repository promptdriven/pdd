# PDD: map

Sentence: "Prompt-driven development CLI, offline verifier, Cloud account pool, local Client JIT host, bundled agent skills, and unattended GitHub Autopilot."

Size: large (16 CORE Stories, 4 parts)

## Parts

| Part | Folder | What it is |
|---|---|---|
| cli | prompts/cli | Headless Rust CLI workspace (`pdd`, `pdd-codex`, `pdd-claude`, `pdd-agy`) and npm/PyPI launchers (`bin/`): command routing, offline lint, deterministic SVG prompt cards (`pdd draw`), stateless proofs (`pdd prove`), machine/repo setup and doctor (`pdd setup`, `pdd init`, `pdd doctor`), Cloud account pool (`pdd accounts`), throughput metrics (`pdd metrics`), and Prompt Interpreter/MCP bridge (`pdd run`, `pdd test`, `pdd mcp`). |
| autopilot | prompts/autopilot | Headless unattended GitHub issue worker (`pdd autopilot`): trusted base `WORKFLOW.md` loader, collaborator trust and claim leases, isolated git worktree execution, deterministic verify and protected-path merge gates, machine-headroom parallel scheduler, and post-merge circuit breaker. |
| jit-host | runtime-jit | Headless local Client JIT host (`Node.js >= 22.16.0`, Python `sim-ast` sandbox, and SQLite artifact inventory) running validated prompt operations locally with zero AI calls. |
| skills | skills | Headless bundled agent skill packages (`/pdd` with six reference guides and `/autopilot` with playbooks and starter templates) embedded into `pdd-setup` and installed into Codex, Claude Code, Gemini, and Antigravity user skill roots. |

## Stories

| Id | Part | Story | Tag |
|---|---|---|---|
| S01 | cli | As a developer, I want `pdd setup` and `pdd init` to install `/pdd` and `/autopilot` skills, register `pdd mcp`, and add the four-line Prompt Space block to repository instructions without touching personal agent profiles, so that Codex, Claude Code, Gemini, and Antigravity start in Prompt Space. | CORE |
| S02 | skills | As a developer, I want bundled `/pdd` and `/autopilot` skills to stay synchronized across user skill roots and clean up retired PDD skill folders without altering non-PDD skills or git checkout symlinks, so that my agents always follow current workflow rules. | CORE |
| S03 | cli | As a developer, I want `pdd doctor`, `pdd update`, and `pdd uninstall` to check `git`, `Node.js >= 22.16.0`, `gh`, PATH splits, and MCP configs read-only, update cleanly across npm, Volta, uv, or pipx, or uninstall cleanly, so that my local installation stays healthy. | CORE |
| S04 | cli | As a developer, I want `pdd --help`, `pdd help prompting`, `pdd status`, `pdd owner`, and `pdd -VV` to teach every command, show offline prompt ownership and changed-code maps, and report the Prompt Interpreter build version, so that I always know what owns each file and which engine runs. | CORE |
| S05 | cli | As a developer, I want `pdd lint`, `pdd lint --diff`, `pdd lint --graph`, and `pdd lint --ai` to check prompts, contracts, Stories, scenarios, boundaries, and architecture offline and with advisory second-eyes AI review, so that contract and link defects surface before code generation. | CORE |
| S06 | cli | As a developer, I want `pdd draw` to render deterministic `<stem>.prompt.svg` cards from each prompt's I/O table and check freshness with `--check`, so that prompt contracts are easy to scan in review. | CORE |
| S07 | cli | As a developer, I want `pdd run` and `pdd mcp` (`try_open`, `try_state`, `try_run`, `try_observe`, `try_check`, `try_save_case`) to preview prompts, Stories, and whole projects live on the Prompt Interpreter, so that I can verify behavior in Prompt Space before writing code. | CORE |
| S08 | cli | As a developer, I want `pdd test` (including `--target code`, `--target both`, `--blind-build`, `--affected`, `--journeys`, `--screen`, `--lf`, `--read`, and `--retry`) and `pdd vector export` to check Story scenarios against prompts and real code, so that expected cases stay separated from implementation code. | CORE |
| S09 | jit-host | As a developer, I want `pdd jit status`, `pdd jit compile`, `pdd jit invalidate`, and `pdd test --jit [--offline]` to compile and validate prompt operations locally in the `sim-ast` sandbox with SQLite caching, so that repeat Checks run locally with zero AI calls. | CORE |
| S10 | cli | As a developer, I want `pdd prove` to run diff-scoped offline lint, matched `pdd.json` verification recipes, and isolated base-vs-head bug-contrast proofs with a `pdd.prove.v2` receipt, so that code changes are proved honestly against the base ref. | CORE |
| S11 | cli | As a developer, I want `pdd accounts` to enroll, import, list, inspect, share, pause, and audit Codex, Claude Code, and Antigravity (`agy`) Cloud accounts with isolated homes and zero automatic credit spend, so that multiple seats stay organized and safe. | CORE |
| S12 | cli | As a developer, I want `pdd codex`, `pdd claude`, and `pdd agy` to launch coding agents through PDD Cloud with automatic quota cooldown rotation and clean active-seat visibility without modifying my personal `~/.codex`, `~/.claude`, or Antigravity settings, so that long sessions continue smoothly. | CORE |
| S13 | autopilot | As a maintainer, I want `pdd autopilot` to load `WORKFLOW.md` and playbooks only from `origin/<base>`, enforce collaborator trust, and acquire durable GitHub claim leases with native blocked-by ordering, so that untrusted PR edits can never hijack automation. | CORE |
| S14 | autopilot | As a maintainer, I want `pdd autopilot start` and `tick` to run coding-agent stages in isolated git worktrees with secret-scrubbed environments, live RAM/disk/CPU headroom guards, and Cloud seat leasing, so that parallel workers never exhaust my machine or leak tokens. | CORE |
| S15 | autopilot | As a maintainer, I want `pdd autopilot` to gate merges behind deterministic `pdd prove` verification, break-testing, cross-family blind review, protected-path checks, green CI on the exact head SHA, and a fail-closed post-merge circuit breaker, so that only verified PRs merge in `auto` mode. | CORE |
| S16 | cli | As a maintainer, I want `pdd metrics` to aggregate Autopilot ledger runs and GitHub issue/PR throughput across daily or weekly windows in any timezone, so that I can measure merge conversion and regressions. | CORE |

## Journeys

| Id | Journey | Stories |
|---|---|---|
| J1 | Install PDD, sync `/pdd` and `/autopilot` skills, register MCP, and initialize a repository | S01, S02, S03, S04 |
| J2 | Author prompts and contracts, lint, draw cards, preview via Run, test on Prompt Interpreter or Client JIT, and prove code | S05, S06, S07, S08, S09, S10 |
| J3 | Enroll and launch Codex, Claude Code, and Antigravity (`pdd agy`) seats through PDD Cloud with quota visibility and rotation | S11, S12 |
| J4 | Run unattended Autopilot issue triage, isolated solve, verify and merge gates, circuit breaker, and metrics | S13, S14, S15, S16 |

## Questions

| Id | Question | Recommendation | Example | Answer |
|---|---|---|---|---|
| Q1 | Should `pdd.json` add an explicit `scope: "integration"` recipe covering cross-crate CLI, Autopilot, and Accounts integration tests? | Add a workspace cross-part integration recipe in `pdd.json` `verify.paths` matching `crates/**` and `product/plan.md`. | `"id": "workspace-integration", "scope": "integration", "when": ["crates/**", "product/plan.md"]` | |
| Q2 | Should `pdd draw --check` run automatically during `pdd lint` for prompts with an I/O table? | Keep `pdd draw --check` as an explicit check in CI and `pdd.json` until every prompt carries an I/O table. | `pdd draw --check prompts/` | |

## Rules to check

| Id | Owner | Rule | Verified By |
|---|---|---|---|
| R1 | cli | Prompts own behavior; code files carry single `// Prompt:` ownership headers and `pdd lint` checks links, contract anchors, world keys, and boundaries offline with zero AI calls. | `pdd lint`, `cargo test -p pdd-lint` |
| R2 | cli | `pdd setup`, `pdd update`, and `pdd uninstall` never modify non-PDD skills, personal `~/.codex`/`~/.claude`/Antigravity data, or developer git checkout symlinks. | `cargo test -p pdd-setup` |
| R3 | cli | Only `pdd test`, `pdd run`, `pdd -VV`, and `pdd mcp` contact `PDD_RUNTIME_URL` using the caller's `gh` token; `pdd accounts` never spends usage-reset credits automatically. | `cargo test -p pdd-runtime -p pdd-accounts` |
| R4 | jit-host | Client JIT requires `Node.js >= 22.16.0` and `python3`, never loads `runtime-jit/` from the target repository, keeps only validated artifacts, and makes zero network calls under `--offline`. | `node --test test/client-jit-host.test.mjs test/client-jit-host.formal.test.mjs` |
| R5 | autopilot | Autopilot reads `WORKFLOW.md` and playbooks only from `origin/<base>`, scrubs secrets from child environments and outbound logs, requires verify + break-it + cross-family review + CI on the exact head SHA before merging in `auto` mode, and fails closed on post-merge circuit breaker trips. | `cargo test -p pdd-autopilot` |
