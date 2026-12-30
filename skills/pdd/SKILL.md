---
name: pdd
description: Build and change software using plain-language prompts, Stories, and tests that run as a working app before code exists. Use for products, features, bugs, or small changes.
metadata:
  pdd-skills: 0.2.13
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

> **"Make me an app" is not a request for code.** PDD already runs the prompt itself as a working app. Write zero implementation code in Prompt Space.

## The Prompt Space loop

1. **Write & lint.** Run `pdd status` (or `pdd init` in a new repo). For 2+ separate programs (UI + server/CLI), read [Product](references/product.md) first so parts stay separate. Write prompts, Stories, and tests from the request or contract, then run `pdd lint --fix`.
2. **Prove with Stories.** Run `pdd test --no-open`. Fix failed (`1`) or refused (`4`) Stories and rerun with `--lf` (or by name); unchanged passes reuse automatically. On exit `3`, run `pdd test --read <BATCH> --details`. On unresolved failures or exit `5`, stop and report the blocker — never code around a failing test (access: `pdd request-access --status`, `gh auth login`, `pdd request-access`).
3. **Hand back the working app.** Check clarity ([Review](references/review.md)). Report results and any `Not proved:` gaps; end with the open command (`pdd <PROMPT.md|STORY>`). Open live only if asked; passing Stories finish headless.

Ask before hard-to-undo choices with a recommendation; if headless, take the safest choice and report it.

## Guides

Read the first two every time; open others only when needed.

| Working on | Guide |
|---|---|
| Prompts (app, CLI, API, library) | [Prompting](references/prompting.md) |
| Stories, scenarios, ports | [Stories](references/stories.md) |
| Screens, `.ui.svg`, diagrams | [Screens](references/screens.md) |
| 2+ separately running programs | [Product](references/product.md) |
| Prompt or blind code review | [Review](references/review.md) |
| Code (only when asked) | [Code Space](references/code-space.md) |

Examples: [screen](examples/interactive-app/prompts/parking-meter.prompt.md), [terminal tool](examples/cli-service/prompts/loan.prompt.md), [multi-part map](examples/multi-part/product/map.md).
