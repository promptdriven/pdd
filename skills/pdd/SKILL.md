---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.2.14
---

# PDD

Prompts own behavior. Stories state outcomes. Checks supply evidence.

## 0. Orient

Run `pdd status --json`. If `has_pdd_block` is false, suggest `pdd init` once (run for new repos or on request). Read the relevant prompts, code, and tests. Pick the first match:

1. **Product:** two or more parts. Follow [Product](references/product.md).
2. **Bug:** reproduce first; treat fix ideas as clues. If the prompt is right, record `Defect:` and `Not caught because:`, then fix code test-first.
3. **Feature:** update the owning prompt, Stories, and tests without breaking existing Stories.
4. **Small change:** docs, CI, config, or lockfiles that no prompt owns. Confirm with `pdd status --changed` and `pdd owner PATH`.

Ask only at material forks (public API, UX, security, data loss, rework) with a default. If headless, record the safest choice and continue.

## 1. Author in Prompt Space

Write `.prompt.md`, `.ui.svg`, Stories, and scenario JSON — zero implementation code (`index.html`, `src/`). Leave card SVGs and links to `pdd lint --fix` / `pdd draw`. Read [Prompting](references/prompting.md) and [Stories](references/stories.md) first; open another guide only when its References line applies.

A part runs on its own: a UI, server, CLI, worker, or device app.

| Work | How |
|---|---|
| One prompt or surface | Write every file yourself. Add no `product/` folder (except `product/design.md` for 2+ screens). |
| Multiple prompts in one part | Lock shared names first: routes, operations, `Returns`, errors, ports, `Tag#id`, `state.*`. Then prompts, then Stories. |
| Two or more parts | Lock contracts and run `pdd lint --contracts`. Spawn one worker per `ready` run in `pdd status --slices --json` (`depth <= 1`, cap `5`); workers run `pdd lint PATH...` on own paths only and never run `pdd draw` or edit frozen Stage 0 files. |

Derive expected values from the request or contract, never from the prompt you just wrote.

## 2. Commands and exit codes

```sh
pdd lint --fix                             # fix links, draw cards, check offline
pdd lint PATH...                           # worker: check only your own files
pdd test --no-open [STORY...]              # prove Stories
pdd test --no-open --lf                    # rerun only the failures
pdd test --read BATCH --details            # read a running or finished batch
pdd PROMPT --call OP --input JSON --json   # run one operation headlessly
pdd PROMPT -- <args...>                    # pass flags (including --help) to a CLI prompt
pdd PROMPT --page                          # open for a person (or --serve [PORT])
```

| Exit | Meaning | Do this |
|---|---|---|
| 0 | passed | move on |
| 1 | check failed | fix prompt or test, then rerun `--lf` |
| 2 | wrong command | fix flags or arguments |
| 3 | running or unknown | `--read` the batch; do not resend |
| 4 | refused | fix the named file or follow the printed reason, then rerun that Story by name |
| 5 | not run: access or busy server | retry once, then report `Not proved:` |
| 6 | screen not ready | fix screen readiness before rechecking `--screen` |

Batches return one exit code in precedence `3 → 5 → 4 → 1 → 0`, so `3`, `5`, or `4` can hide failures (`1`). Read every row.

## 3. Prove and review in Prompt Space

1. Run `pdd lint --fix` and fix every error (`pdd lint --ai` is a recommended advisory review). For multi-prompt or multi-part work, run one read-only review pass (`contracts`, `coverage`, `security`) and fix gaps.
2. Run `pdd test --no-open`. Iterate failures with `--no-open --lf`, rerun refused Stories (`4`) by name, and finish with a complete `pdd test --no-open` run before declaring green (stop after three identical failures, or two exit `5` / unresolved `3` blockers under `Not proved:`).
3. Green Stories finish this step. Open a live surface (`pdd <PROMPT.md|STORY|.>`) only for a person who is present or asks (keep URLs private). If a live run shows a wrong result, add a failing check first, then fix the prompt. If only the session fails, report it under `Not proved:`.
4. Do the [reader review](references/review.md) once. Share diff, cases, and real results. Follow the [approval rules](references/prompting.md#5-expected-values-approvals-and-merges).

If a check still fails or could not run, stop and report the blocker unless the person opts out. For access, run `pdd request-access --status`, then help with `gh auth login` and `pdd request-access`.

Move to Code Space only when the person asks and checks pass (or they explicitly waive checks). "All the way" covers the request once checks pass. Pure code bugs and small changes need no separate approval while contracts hold.

## 4. Build and verify in Code Space

Follow [Verification](references/verification.md). Map each approved criterion 1:1 to a native test. Exercise the real surface and run native tests, `pdd lint --diff`, and `pdd prove` (or `pdd prove contrast` for trivial pure code fixes). Ask before using personal credentials. For non-trivial work, give a fresh verifier and a [blind reviewer](references/review.md#4-blind-read-only-reviewer-brief-step-4) clean paths and zero builder chat.

Before committing, inspect `git status` and `git diff`, stage named paths only, and open one PR unless `Through: prompt-pr`.

## References

- [Prompting](references/prompting.md) and [Stories](references/stories.md): every task.
- [Product](references/product.md): two or more parts.
- [UI and screens](references/ui-and-screens.md): any screen.
- [Ports and native code](references/ports-and-native.md): CLIs, outside effects, existing code.
- [Story harnesses](references/story-harnesses.md): simulated ports, seed data, faults, local proof (`--mock` to skip).
- [Verification](references/verification.md): Code Space.
- [Review](references/review.md): reader, premise, and blind review.
