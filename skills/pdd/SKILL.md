---
name: pdd
description: Prompt-driven development for any language. Use for new apps, products, features, bugs, or unowned changes in PDD repos.
metadata:
  pdd-skills: 0.2.15
---

# PDD

Prompts own behavior. Stories state outcomes. Checks supply evidence. The Prompt Interpreter runs prompts as a working app, so Prompt Space completes without code.

## 0. Orient

Run `pdd status --json`. If `has_pdd_block` is false, run `pdd init` in a new repo; else suggest it once. Read the request and named requirements docs in full. Pick the first match:

1. **Bug:** reproduce first. Wrong prompt: add failing check, fix it. Right prompt: record `Defect:` and `Not caught because:`, fix code test-first ([Verification](references/verification.md)).
2. **Small change:** unowned docs, CI, config, lockfiles (`pdd owner PATH`). Edit and run repo checks.
3. **Feature:** update owning prompt, Stories, checks; keep other Stories green.
4. **New app or product:** author in Prompt Space (§1).

Ask only at material forks (API, UX, security, data loss, money, rework) with a default; headless, pick the safest choice, record it, continue.

## 1. Shape and reading routes

A part runs or ships on its own (screen app, API/server, CLI, worker, library/SDK, pipeline, firmware). A requirements doc is a PRD, spec, or issue with more rules than one Story holds.

| Scope | Add | Read |
|---|---|---|
| Short request, one part | prompts, views, Stories, tests | [Prompting](references/prompting.md), [Stories](references/stories.md) |
| Requirements doc, one part | + `product/map.md` (`## Requirements`, `## Stories`) | [Product §1–2](references/product.md), Prompting, Stories |
| Two or more parts | + Stage 0 (`product/`, `contracts/`), slices | all of [Product](references/product.md), Prompting, Stories |

Read a surface guide once when needed (reopen only at sections lint/test names):
- Screens / `.ui.svg`: [UI and screens](references/ui-and-screens.md)
- Effects, CLI, `kind: native-only`, brownfield: [Ports and native code](references/ports-and-native.md)
- Bindings, seeds, faults, call counts, local proof: [Story harnesses](references/story-harnesses.md)

## 2. Prompt Space

Write `.prompt.md`, `.ui.svg`, Stories, and scenario JSON — zero code in any language. `pdd lint --fix` draws cards and fixes links. Expected values come from the request, requirements doc, or contract, not your prompt ([rules](references/prompting.md#5-expected-values-approvals-and-merges)).

```sh
pdd lint --fix             # offline lint/cards (worker: pdd lint PATH...)
pdd test --no-open [STORY] # prove Stories (cached; --lf reruns failures)
pdd test STORY --step ID   # diagnostic: one step
pdd test --read BATCH      # read batch status
pdd PROMPT --call OP --input JSON --json # probe op (or: -- ARGS)
```

| Exit | Meaning | Action |
|---|---|---|
| 0 | passed | continue |
| 1 | check failed | fix prompt/test, `--lf` |
| 2 | bad command | fix flags/args |
| 3 | running/unknown | `--read` batch; do not resend |
| 4 | refused | fix file/reason, rerun Story |
| 5 | not run (access/busy) | retry once, else `Not proved:` |
| 6 | screen not ready | fix readiness, recheck `--screen` |

`pdd test` batches exit with the first of `3, 5, 4, 1, 0`; read every row.

1. Run `pdd lint --fix` until clean; on multi-prompt/part work, run `pdd lint --ai` once (`contracts`, `coverage`, `security`) and fix gaps.
2. Run `pdd test --no-open`, iterate `--lf`, rerun refused (`4`) Stories by name, finish with a full `pdd test --no-open`. Stop after 3 identical failures or 2 exit `5` / unresolved `3` blockers (`Not proved:`).
3. Confirm closure: every declared op, error code, control, and requirement row has a passing check or `Not proved:`. Reread changed prompts as a newcomer (scope, contract, exact codes/strings, behavior over code, table/diagram for branches).

Passing Stories with full coverage finish headless Prompt Space. With a person present, share diff, cases, results, and `pdd <PROMPT.md|STORY|.>` (keep URLs private); on a live defect, add a failing check first. If blocked, stop unless they opt out (`pdd request-access --status`, `gh auth login`, `pdd request-access`).

## 3. Code Space

Code only when asked and checks pass (or waived); pure code bugs and unowned small changes need no approval while contracts hold. Follow [Verification](references/verification.md) (`pdd lint --diff`, native tests, `pdd prove`) and [Review](references/review.md). Stage named paths only after `git diff`; open one PR unless `product/plan.md` sets staged prompt PRs.
