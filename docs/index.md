# PDD documentation

New to PDD? Read the [README](../README.md), then the [Usage guide](USAGE.md).

## Start here

- [Usage guide](USAGE.md): from install to pull request in five steps.
- [Prompting guide](PROMPTING.md): plain-English prompts, `.prompt.svg` cards, `.ui.svg` mockups, Stories, and reviews.
- [Troubleshooting](TROUBLESHOOTING.md): run `pdd doctor`, then find your fix.

## Do more

- [CLI reference](cli.md): the everyday cheat sheet and every `pdd` command.
- [Autopilot](AUTOPILOT.md): turn GitHub issues into verified PRs with `/autopilot`, offline safety gates (`pdd autopilot check-policy|verify-receipt|ship-check`), Herdr Mission-Control in a live Herdr session, and `pdd metrics`.
- [Build a whole product](build-a-whole-product.md): multi-part maps, plans, topic contracts, and cross-part journeys.
- [Workflows in depth](workflows.md): the four modes of `/pdd`, `pdd prove`, and Autopilot.
- [File an issue](ISSUES.md): how you or your agent files a clear bug report or feature request for `pdd`.

## Product docs and contracts for this repository

- [Product architecture](../product/architecture.md): system diagram, Rust crates, runtime host, journeys, and design rules.
- [Product map](../product/map.md): parts, Stories, and journeys of PDD itself.
- [Product plan](../product/plan.md): part boundaries, runs, and prompt ownership.
- [Contracts index](../contracts/world.md): shared state ownership and topic contracts (`cli`, `accounts`, `setup`, `lint-and-prove`).

## For agents

Your coding agent reads these canonical guides. They are the full rules.

- [The `/pdd` skill](../skills/pdd/SKILL.md): step-by-step workflow for `product`, `bug`, `feature`, and `small-change`.
- Prompt layout, clear rules, ports, and approvals. [Prompting guide](../skills/pdd/references/prompting.md)
- Stories, compact scenario JSON, shared worlds, and port bindings. [Story guide](../skills/pdd/references/stories.md)
- [Screens, mockups, and diagrams](../skills/pdd/references/screens.md): screens in prose, `.ui.svg` mockups, timers, keys, and screen checks.
- [Product roadmaps](../skills/pdd/references/product.md): maps, plans, topic contracts, and `product/architecture.md`.
- [Code Space](../skills/pdd/references/code-space.md): ownership headers, `kind: native-only` adapters, brownfield adoption, and `pdd prove`.
- [Review](../skills/pdd/references/review.md): reader checks, `pdd lint --ai`, premise challenge, and blind review.
- [The `/autopilot` skill](../skills/autopilot/SKILL.md): autonomous GitHub issue-to-PR workflow and playbooks.

## Advanced reference

- [CLI details](cli-internals.md): Rust workspace architecture, `@promptdriven/runtime-client` seam, limits, file formats, caches, waits, and recovery steps.
