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
- [Report a problem](ISSUES.md): how you or your agent files a clear issue about `pdd`.

## Product docs and contracts for this repository

- [Product requirements (PRD)](../PRD.md): vision, three-pillar architecture, principles, and issue-triage authority.
- [Interactive product map](prd-map.html): self-contained clickable zoom viewer for the three PDD pillars and hosted boundary.
- [Product architecture](../product/architecture.md): system diagram, Rust crates, runtime host, journeys, and design rules.
- [Product map](../product/map.md): parts, Stories, and journeys of PDD itself.
- [Product plan](../product/plan.md): part boundaries, runs, and prompt ownership.
- [Contracts index](../contracts/world.md): shared state ownership and topic contracts (`cli`, `accounts`, `setup`, `lint-and-prove`).

## For agents

Your coding agent reads these canonical guides. They are the full rules.

- [The `/pdd` skill](../skills/pdd/SKILL.md): step-by-step workflow for `product`, `bug`, `feature`, and `small-change`.
- Module ownership, prompt layout, and approvals. [Prompting guide](../skills/pdd/references/prompting.md)
- Stories and compact scenario JSON. [Story guide](../skills/pdd/references/stories.md)
- External ports, CLI boundaries, native adapters, and brownfield adoption. [Ports and native code](../skills/pdd/references/ports-and-native.md)
- Shared worlds, fault simulation, and `--live-local`. [Story harnesses](../skills/pdd/references/story-harnesses.md)
- [Product roadmaps](../skills/pdd/references/product.md): maps, plans, topic contracts, and `product/architecture.md`.
- [UI and screens](../skills/pdd/references/ui-and-screens.md): screens in prose, `.ui.svg` mockups, timers, keys, and live runs.
- [Verification](../skills/pdd/references/verification.md): real-path tests, property checks, Deliberate-Break Probe, and `pdd prove`.
- [Review](../skills/pdd/references/review.md): reader checks, `pdd lint --ai`, premise challenge, and blind review.
- [The `/autopilot` skill](../skills/autopilot/SKILL.md): autonomous GitHub issue-to-PR workflow and playbooks.

## Advanced reference

- [CLI details](cli-internals.md): Rust workspace architecture, `@promptdriven/runtime-client` seam, limits, file formats, caches, waits, and recovery steps.
