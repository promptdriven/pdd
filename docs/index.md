# PDD documentation

New to PDD? Read the [README](../README.md), then the [Usage guide](USAGE.md).

## Start here

- [Usage guide](USAGE.md): from install to pull request in five steps.
- [Prompting guide](PROMPTING.md): how to ask, and what a prompt and a Story look like.
- [Troubleshooting](TROUBLESHOOTING.md): fixes for common problems.

## Do more

- [CLI reference](cli.md): the cheat sheet and every command.
- [Autopilot](AUTOPILOT.md): let PDD work on your GitHub issues.
- [Build a whole product](build-a-whole-product.md): plan a product with several parts.
- [Workflows in depth](workflows.md): the four modes of `/pdd`, and Autopilot.
- [Report a problem](ISSUES.md): how you or your agent files a clear issue about pdd.

## For agents

Your agent reads these files. They are the full rules.

- [The `/pdd` skill](../skills/pdd/SKILL.md): the steps for `product`, `bug`, `feature` and `small-change`.
- [Prompting guide for agents](../skills/pdd/references/prompting.md): module ownership, `// Prompt:` headers and approvals.
- [Story guide](../skills/pdd/references/stories.md): Stories, test files and checks.
- [Product roadmaps](../skills/pdd/references/product.md): maps, plans and contracts for a product with several parts.
- [Ports and CLI](../skills/pdd/references/ports-and-cli.md): fakes for outside services, command-line programs and `pdd mcp`.
- [UI and screens](../skills/pdd/references/ui-and-screens.md): screens, `.ui.svg` drawings and previews.
- [Verification](../skills/pdd/references/verification.md): real-path tests and `pdd prove`.
- [Formal verification](../skills/pdd/references/formal.md): checks for modules with strict rules.

## Internal & advanced reference

Low-level interpreter details and repository maintenance guides live under `docs/internal/`:

- [CLI internals](internal/cli-internals.md): exact limits, file formats, caches, waits and recovery steps.
- [Interpreter boundaries](internal/runtime-boundaries.md): what the interpreter can and cannot run.
- [Interpreter capacity and retries](internal/lint-capacity.md): wait queues, slot limits and retries.
- [Runtime bindings](internal/runtime-bindings.md) and [Runtime interface admission](internal/runtime-interface-admission.md): how resources bind.
- [Prompt re-entry verification](internal/prompt-reentry-verification.md): checks after an edit to a prompt.
- [Refactor runbook](internal/refactor-runbook.md): structural maintenance for agent-maintained repositories.
