# Autopilot workflow and playbook loader

Own `src/autopilot/workflow-loader.mjs`. It reads optional repo `WORKFLOW.md` and `.pdd/autopilot/*.md` playbooks strictly from trusted `origin/<base>` (falling back to bundled zero-config defaults when absent), validates configuration fail-closed, and safely ejects bundled playbooks into a repository.

## Domain decisions

- **Zero repo config required.** When `WORKFLOW.md` is absent on `origin/<base>`, `loadWorkflow` returns safe zero-config defaults (`mode: 'observe'`, `allow_same_family_in_observe: true`, `buffer_minutes: 0`, `max_open_prs: null`, `appears_twice_action: 'ask_human'`, `prompt_space_handoff: 'auto-continue'`, `pr_style: '2-pr'`, `max_batch_size: null`, `max_repair_rounds: 3`, `closed_history_days: 120`).
- **Allowlisted playbooks and immutable protected paths.** Bundled playbooks: `WORKFLOW.md`, `TOPIC-SHARDER.md`, `BACKLOG-PLANNER.md`, `ISSUE-CLASSIFIER.md`, `ISSUE-BEEFER.md`, `PROMPT-SPACE.md`, `SOLVE.md`, `BREAK-IT.md`, `REVIEW.md`, `LAND.md`, and `INVESTIGATE.md`. Immutable protected paths (`.github/workflows/**`, `.github/actions/**`, `CODEOWNERS`, `.github/CODEOWNERS`, `docs/CODEOWNERS`, `WORKFLOW.md`, `.pdd/autopilot/**`, `pdd.json`, `package.json`, `pyproject.toml`, `Cargo.toml`, `go.mod`, `Gemfile`, `pom.xml`, `build.gradle`, `build.gradle.kts`, `Makefile`) are always unioned into `protected_paths`.
- **Lean frontmatter parser (`parseYamlFrontmatter`).** Reads `---` ... `---` frontmatter using either embedded JSON or clean subset YAML (mappings, nested mappings, block/flow arrays, flow maps, quoted/unquoted scalars, `#` comments). Rejects missing delimiters, tabs, duplicate/prototype keys, and nesting > 32 fail-closed with `WorkflowValidationError`.
- **Simple `unwrapEnvArgv`.** Unwraps leading `env` executable and `KEY=VALUE` assignments without a heavy POSIX shell-splitting state machine, while still validating executable names and blocking `agy` from combining `--mode plan` with `--disable-slash-commands`.
- **Next-Gen Steps 0–7 config keys.** Validates optional `buffer_minutes` (`0..10080`), `max_open_prs` (`null` or `1..500`), `appears_twice_action` (`ask_human` | `auto_pr`), `prompt_space_handoff` (`auto-continue` | `pause-for-approval`), `pr_style` (`2-pr` | `1-pr`), `max_batch_size` (`null` or `1..50`), `require_cross_family_in_auto` (boolean, default `true`), `closed_history_days` (`1..365`, default `120`), `deeper_context` (`sibling_repos`, `read_only_docs`, `read_only_logs`, `mcp_servers`), plus `mode`, `allow_same_family_in_observe`, `base`, `label`, `require_label`, `exclude_labels`, `max_concurrent`, `max_triage_per_tick`, `max_turns`, `timeout_minutes`, `max_cost_usd`, `max_repair_rounds`, `verify_command`, `merge_strategy`, `trusted_users`, `protected_paths`, `hooks`, `metrics`, `resources`, and `providers`.
- **Trusted `origin/<base>` symlink-safe reads.** Inspects `git ls-tree` before `git cat-file blob`, rejecting git symlinks (`120000`) and non-regular entries fail-closed. Never reads `WORKFLOW.md` or playbooks from unmerged PRs or dirty working trees. `ejectPlaybook` refuses symlinks and overwrites only with `force: true`.

## Public contract

- Exports `PLAYBOOK_NAMES`, `IMMUTABLE_PROTECTED_PATHS`, `WorkflowValidationError`, `parseYamlFrontmatter`, `unwrapEnvArgv`, `validateWorkflowConfig`, `loadWorkflow`, `loadPlaybook`, and `ejectPlaybook`.

## Dependencies

- None (pure Node built-ins; zero external npm dependencies).
