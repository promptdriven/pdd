---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.2.8
---

# PDD

Prompts own behavior. Stories state outcomes. Checks supply evidence.

## 0. Orient

Run `pdd status --json` or inspect `prompts/`, `user_stories/`, `pdd.json`, and `AGENTS.md`. For an existing repo with `has_pdd_block: false`, suggest `pdd init` once. Run it for a new repo or on request.

Read the prompts, code, and tests. Pick the first match:

1. **Product** — plan a multi-part roadmap within `## Boundaries`; link sections. [Product guide](references/product.md)
2. **Bug** — reproduce first and treat fix ideas as clues. Stop before changing a public contract or after three identical failures. Fix the bug before adding a feature.
3. **Feature** — change behavior or product code, in `src/`, `app/`, `lib/`, or `packages/`.
4. **Small change** — docs, CI, config, lockfiles, or test upkeep with zero owned or product files. Confirm with `pdd status --changed` and `pdd owner`.

Ask only at material forks (API/schema, UX, security/data loss, or rework). Offer a **default** and say “Reply `ok` or override.” If headless, record the safest default.

## 1. Author in Prompt Space

Read the core guides below. Author `prompts/*.prompt.md`, card SVGs, applicable `views/*.ui.svg`, `user_stories/*.md`, and scenario JSON. Write zero implementation code, including `index.html` and `src/`. For bugs, capture the defect and guard. If the prompt is right, record `Defect:` and `Not caught because:` and use Red→Green TDD.

## 2. Coordinate related artifacts

Set up directories and lock the shared contract first. Use `contracts/` and `product/plan.md` for multi-part work and `product/design.md` for 2+ screens. Agree on paths, routes, operations, ports, errors, `Tag#id` and `state.*` names, exact rules, values, labels, and named criteria.

For new UI or multi-artifact work, end the contract turn and start one parallel wave next turn. Give workers exclusive paths, the contract, and guides to read. Start Story workers first (one per Story and scenario pair, using the contract without mockup coordinates). Start UI workers in that wave (one per screen or group in `prompts[/<part>]/views/`) while you draft prompts. For a single file or unavailable workers, draft prompts, mockups, then cases as applicable.

Wait after drafting without polling, mid-run chat, or early lint. On failure or timeout, confirm the worker stopped or is isolated, then inspect its edits before recovery. Otherwise stop and report. Preserve unrelated edits, checks, and mockups. Reconcile the contract and escalate conflicts.

## 3. Prove and review in Prompt Space

1. Run `pdd lint --fix` after integration. It syncs cards and lints. Reuse a clean result while files are unchanged. Advisory `pdd lint --ai` is available. If needed, chain `pdd lint --fix && pdd draw --check`.
2. Run `pdd test --jit [STORY...]` with Node 22.16+. On exit `2` or `5`, use `pdd test [STORY...]`. Read reports with `pdd test --read --details`. Repair exit `1`. After two service failures (exit `5`, server `4`, or unresolved `3`), stop and report the command, exit, and sanitized error under `Not proved:`.
3. Run the surface on the Interpreter with `pdd <PROMPT.md|STORY|.>`: `--cli`, `--serve [PORT]`, trailing `[ARGS...]` or `--page --tab call` for typed operations, and `--page` for UI. Keep session URLs private.
4. Do the [reader review](references/review.md) and premise challenge where applicable. Share the diff, cases, and real results in one screen. Follow the [approval and merge rules](references/prompting.md#5-expected-values-approvals-and-merges).

If only lint ran or the Interpreter checks fail, stop and report unless the person explicitly opts out. Check `pdd request-access --status` if access is unavailable. Help the person use `gh auth login` and `pdd request-access` as needed.

Move to Code Space on request once checks pass or the person explicitly opts out. “All the way” covers the move when checks are green. Pure code bugs and small changes skip separate approval if the contract stays intact. Run applicable checks.

## 4. Build and verify in Code Space

Read [Verification](references/verification.md). Exercise the real surface, maintain `verify.checks`, and cover approved criteria one-to-one in native tests. Run `pdd lint --diff`, native tests, safe live checks (ask before using personal credentials), and `pdd prove`. Use `pdd draw --check` if cards lack current proof.

Verify trivial pure code fixes in-session with `pdd prove contrast --base REF --test CMD --expect TEXT`. For non-trivial changes, give a fresh verifier and blind read-only reviewer clean paths and zero builder chat. Report unavailable independent or live proof under `Not proved:`. [Blind review](references/review.md#4-blind-read-only-reviewer-brief-step-4)

Before a local commit, inspect `git status` and the diff. Pause on unrelated staged or mixed edits. If lint needs rerunning, chain `pdd lint --fix && git add <files> && git commit ...`. Stage named paths or hunks and commit in that turn. When publishing is requested, deliver one PR unless the plan uses `Through: prompt-pr`.

## References

- [Prompting](references/prompting.md) and [Stories](references/stories.md) for every prompt and Story authoring task.
- [Product](references/product.md) for part boundaries, contracts, maps, and plans.
- [UI and screens](references/ui-and-screens.md) for `.ui.svg` mockups, responsive layout, events, and browser checks.
- [Ports and native code](references/ports-and-native.md) for CLI boundaries, external effects, adapters, and brownfield changes.
- [Story harnesses](references/story-harnesses.md) for seed worlds, simulation, faults, `--live-local`, and cross-space checks.
- [Verification](references/verification.md) for Code Space and [Review](references/review.md) for reader, premise, and blind checks.
