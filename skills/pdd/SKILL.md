---
name: pdd
description: Build and change software using plain-language prompts, Stories, and tests that run as a working app before code exists. Use for products, features, bugs, or small changes.
metadata:
  pdd-skills: 0.2.14
---

# PDD

Write behavior in plain language. **PDD runs the prompt itself as a working app.** Code comes later, only when asked.

## The files

| File | Holds |
|---|---|
| `prompts/*.prompt.md` | What one module does and never does |
| `prompts/views/*.ui.svg` | Screen mockup (screens only) |
| `user_stories/*.md` | User outcomes as numbered criteria |
| `tests/*.json` | Steps and exact checks for that Story |

`pdd lint` checks these locally (0 AI, 0 network). `pdd test --no-open` runs them on the Prompt Interpreter.

## Where to stop

| User request | Finish line |
|---|---|
| Make, build, add, or change behavior | **Prompt Space:** prompts, mockups (if UI), Stories, tests. Stop when Stories pass; end with the open command. |
| "Write the code" or build in a named language | **Code Space:** follow [Code Space](references/code-space.md); prove with Stories and repo checks. |
| Bug where the prompt is right | **Code Space:** failing test first, fix code, verify green. |
| Unowned docs, CI, or config | Edit directly and run repo checks. |

> **"Make me an app" or "Make me my product from PRD.md" is not a request for code.** PDD already runs the prompt itself as a working app. Write zero implementation code in Prompt Space.

## Pick the right shape first

Run `pdd status` (or `pdd init` in a new repo) and read any PRD or spec file completely before writing files.

| Scope | How to build |
|---|---|
| **Full product, PRD / requirements spec, or multi-part system** (separate runtime tiers or broad multi-domain product) | **Read [Product](references/product.md) FIRST.** Never compress a PRD or product into 1–3 prompts or a sample subset. Decompose into separate runtime parts (`prompts/<part>/`), lock Stage 0 (`product/{map,plan,architecture}.md` + topic `contracts/*.md` + `contracts/world.md`) and run `pdd lint --contracts && pdd status --slices --json`, then spawn parallel slice workers to build and prove **100% of `CORE` Stories and cross-part Journeys**. |
| **Single small app, screen, CLI, or feature change** | Read [Prompting](references/prompting.md) and [Stories](references/stories.md) (plus [Screens](references/screens.md) for UI). Write prompts, mockups, Stories, and tests directly — skip `product/` (except `product/design.md` for 2+ screens). |

## The Prompt Space loop

1. **Write & lint.** Author prompts, Stories, and tests derived from the request, PRD, or locked contract (never copying guesses from a prompt you just wrote). Run `pdd lint --fix` (or `pdd lint PATH...` inside parallel slice workers).
2. **Prove with Stories.** Run `pdd test --no-open`. Fix failed (`1`) or refused (`4`) Stories and rerun with `--lf` (or by name); unchanged passes reuse cache automatically. On exit `3`, run `pdd test --read <BATCH> --details`. **Always finish with a complete `pdd test --no-open` run before declaring green** so zero failing Stories stay unresolved. On unresolved failures or exit `5`, stop and report the blocker — never code around a failing test (access: `pdd request-access --status`, `gh auth login`, `pdd request-access`).
3. **Hand back the working app.** Check clarity ([Review](references/review.md)). Report results and any `Not proved:` gaps; end with the open command (`pdd <PROMPT.md|STORY>`). Open live only if asked; passing Stories finish headless.

Ask before hard-to-undo choices with a recommendation; if headless, take the safest choice and report it.

## Guides

| Working on | Guide |
|---|---|
| **Whole products, PRDs / specs, or 2+ parts (read FIRST)** | [Product](references/product.md) |
| Prompts (app, CLI, API, library — read every time) | [Prompting](references/prompting.md) |
| Stories, scenarios, ports (read every time) | [Stories](references/stories.md) |
| Screens, `.ui.svg`, diagrams | [Screens](references/screens.md) |
| Prompt or blind code review | [Review](references/review.md) |
| Code (only when asked) | [Code Space](references/code-space.md) |

Examples (single-surface reference only — never collapse a full PRD to one-prompt scale): [screen](examples/interactive-app/prompts/parking-meter.prompt.md), [terminal tool](examples/cli-service/prompts/loan.prompt.md), [multi-part map](examples/multi-part/product/map.md).
