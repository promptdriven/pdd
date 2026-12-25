# PDD: map

Sentence: "Prompt-driven development CLI, offline verifier, Cloud account pool, local Client JIT host, bundled /pdd and /autopilot skills, and throughput metrics."

Size: large (14 CORE Stories, 3 parts)

## Parts

| Part | Folder | What it is |
|---|---|---|
| cli | prompts/cli | Headless 10-crate Rust CLI workspace (`pdd`, `pdd-codex`, `pdd-claude`, `pdd-agy`) and npm/PyPI launchers (`bin/`): command routing, offline lint, deterministic SVG prompt cards (`pdd draw`), stateless proofs (`pdd prove`), machine/repo setup, `pdd install herdr`, and doctor (`pdd setup`, `pdd init`, `pdd doctor`), Cloud account pool (`pdd accounts`), lean `pdd autopilot` guide, throughput metrics (`pdd metrics`), and Prompt Interpreter/MCP bridge (`pdd run`, `pdd test`, `pdd mcp`). |
| jit-host | runtime-jit | Headless local Client JIT host (`Node.js >= 22.16.0`, Python `sim-ast` sandbox, and SQLite artifact inventory) running validated prompt operations locally with zero AI calls. |
| skills | skills | Headless bundled agent skill packages (`/pdd` with six reference guides and `/autopilot` with playbooks, templates, and automatic Herdr Mission-Control selection inside a live Herdr session) embedded into `pdd-setup` and installed into Codex, Claude Code, Gemini, and Antigravity user skill roots. |

## Stories

| Id | Part | Story | Tag |
|---|---|---|---|
| S01 | cli | As a developer, I want `pdd setup` and `pdd init` to install `/pdd` and `/autopilot` skills, register `pdd mcp`, and add the four-line Prompt Space block to repository instructions without touching personal agent profiles, so that Codex, Claude Code, Gemini, and Antigravity start in Prompt Space. | CORE |
| S02 | skills | As a developer, I want bundled `/pdd` and `/autopilot` skills to stay synchronized across user skill roots and clean up retired PDD skill folders without altering non-PDD skills or git checkout symlinks, so that my agents always follow current workflow rules. | CORE |
| S03 | cli | As a developer, I want `pdd doctor`, `pdd update`, `pdd install herdr`, and `pdd uninstall` to check `git`, `Node.js >= 22.16.0`, `gh`, PATH splits, and MCP configs read-only, update cleanly across npm, Volta, uv, or pipx, install Herdr Mission-Control, or uninstall cleanly, so that my local toolchain stays healthy. | CORE |
| S04 | cli | As a developer, I want `pdd --help`, `pdd help prompting`, `pdd autopilot`, `pdd status`, `pdd owner`, and `pdd -VV` to teach every command, point to `/autopilot` and `pdd install herdr`, show offline prompt ownership and changed-code maps, and report the Prompt Interpreter build version, so that I always know what owns each file and which engine runs. | CORE |
| S05 | cli | As a developer, I want `pdd lint`, `pdd lint --diff`, `pdd lint --graph`, and `pdd lint --ai` to check prompts, contracts, Stories, scenarios, boundaries, and architecture offline and with advisory second-eyes AI review, so that contract and link defects surface before code generation. | CORE |
| S06 | cli | As a developer, I want `pdd draw` to render deterministic `<stem>.prompt.svg` cards from each prompt's I/O table and check freshness with `--check`, so that prompt contracts are easy to scan in review. | CORE |
| S07 | cli | As a developer, I want `pdd run` and `pdd mcp` (`try_open`, `try_state`, `try_run`, `try_observe`, `try_check`, `try_save_case`) to preview prompts, Stories, and whole projects live on the Prompt Interpreter, so that I can verify behavior in Prompt Space before writing code. | CORE |
| S08 | cli | As a developer, I want `pdd test` (including `--target code`, `--target both`, `--blind-build`, `--affected`, `--journeys`, `--screen`, `--lf`, `--read`, and `--retry`) and `pdd vector export` to check Story scenarios against prompts and real code, so that expected cases stay separated from implementation code. | CORE |
| S09 | jit-host | As a developer, I want `pdd jit status`, `pdd jit compile`, `pdd jit invalidate`, and `pdd test --jit [--offline]` to compile and validate prompt operations locally in the `sim-ast` sandbox with SQLite caching, so that repeat Checks run locally with zero AI calls. | CORE |
| S10 | cli | As a developer, I want `pdd prove` to run diff-scoped offline lint, matched `pdd.json` verification recipes, and isolated base-vs-head bug-contrast proofs with a `pdd.prove.v2` receipt, so that code changes are proved honestly against the base ref. | CORE |
| S11 | cli | As a developer, I want `pdd accounts` to enroll, import, list, inspect, share, pause, and audit Codex, Claude Code, and Antigravity (`agy`) Cloud accounts with isolated homes and an owner's choice for saved resets and credits, so that multiple seats stay organized and safe. | CORE |
| S12 | cli | As a developer, I want `pdd codex`, `pdd claude`, and `pdd agy` to launch coding agents through PDD Cloud with automatic quota cooldown rotation and clean active-seat visibility without modifying my personal `~/.codex`, `~/.claude`, or Antigravity settings, so that long sessions continue smoothly. | CORE |
| S13 | skills | As a maintainer, I want the `/autopilot` skill (`$autopilot` in Codex) to triage open GitHub issues, read `PRD.md` (primary product authority), `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, and token-budgeted `product/plan.md` strictly from `origin/<base>`, build one verified PR per issue in an isolated worktree using native subagents by default and selecting Herdr Mission-Control inside a live Herdr session, promote repeating repo steps into Prompt-Space specs, run daily high-reasoning miss-triage reports, and gate landing on stateless safety gates (`pdd autopilot check-policy`, `verify-receipt`, `ship-check`), so that repositories progress safely without a separate daemon. | CORE |
| S14 | cli | As a maintainer, I want `pdd metrics` to combine local run ledgers with GitHub issue, PR, and revert history across daily or weekly windows in any timezone, so that I can track issue pool size, merge conversion, and regressions. | CORE |

## Journeys

| Id | Journey | Stories |
|---|---|---|
| J1 | Install PDD, sync `/pdd` and `/autopilot` skills, register MCP, optionally install Herdr, and initialize a repository | S01, S02, S03, S04 |
| J2 | Author prompts and contracts, lint, draw cards, preview via Run, test on Prompt Interpreter or Client JIT, and prove code | S05, S06, S07, S08, S09, S10 |
| J3 | Enroll and launch Codex, Claude Code, and Antigravity (`pdd agy`) seats through PDD Cloud with quota visibility and rotation | S11, S12 |
| J4 | Run `/autopilot` with automatic Herdr Mission-Control selection inside a live Herdr session, enforce offline safety gates, and report throughput with `pdd metrics` | S13, S14 |

## Questions

| Id | Question | Recommendation | Example | Answer |
|---|---|---|---|---|
| Q1 | Should `pdd.json` add an explicit `scope: "integration"` recipe covering cross-crate CLI, Setup, and Metrics integration tests? | Add a workspace cross-part integration recipe in `pdd.json` `verify.paths` matching `crates/**` and `product/plan.md`. | `"id": "workspace-integration", "scope": "integration", "when": ["crates/**", "product/plan.md"]` | |
| Q2 | Should `pdd draw --check` run automatically during `pdd lint` for prompts with an I/O table? | Keep `pdd draw --check` as an explicit check in CI and `pdd.json` until every prompt carries an I/O table. | `pdd draw --check prompts/` | |

## Rules to check

| Id | Owner | Rule | Verified By |
|---|---|---|---|
| R1 | cli | Prompts own behavior; code files carry single `// Prompt:` ownership headers and `pdd lint` checks links, contract anchors, Stories, and boundaries offline with zero AI calls. | `pdd lint`, `cargo test -p pdd-lint` |
| R2 | cli | `pdd setup`, `pdd update`, `pdd install herdr`, and `pdd uninstall` never modify non-PDD skills, personal `~/.codex`/`~/.claude`/Antigravity data, or developer git checkout symlinks. | `cargo test -p pdd-setup` |
| R3 | cli | Only `pdd test`, `pdd lint --remote`, `pdd run`, `pdd -VV`, and `pdd mcp` contact `PDD_RUNTIME_URL` using the caller's `gh` token; the `pdd accounts` CLI never spends a usage-reset credit without an explicit command. | `cargo test -p pdd-runtime -p pdd-accounts` |
| R4 | jit-host | Client JIT requires `Node.js >= 22.16.0` and `python3`, never loads `runtime-jit/` from the target repository, keeps only validated artifacts, and makes zero network calls under `--offline`. | `node --test test/client-jit-host.test.mjs test/client-jit-host.formal.test.mjs` |
| R5 | skills | `/autopilot` reads `PRD.md` (primary product authority), `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, and token-budgeted `product/plan.md` exclusively from `origin/<base>`, defaults to native subagents and selects Herdr Mission-Control inside a live Herdr session, and merges only when `pdd autopilot ship-check --ci-green` passes in `mode: auto` on an exact reviewed head SHA. | `npm run test:tooling`, `cargo test -p pdd-metrics` |
