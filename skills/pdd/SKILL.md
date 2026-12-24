---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.2.10
---

# PDD

Prompts own behavior. Stories state outcomes. Checks supply evidence.

## 0. Orient

Run `pdd status --json` or inspect `prompts/`, `user_stories/`, `pdd.json`, and `AGENTS.md`. Suggest `pdd init` once if `has_pdd_block: false`; run it for new repos or on request.

Read the prompts, code, and tests. Pick the first match:

1. **Product** — plan a multi-part roadmap within `## Boundaries`; link sections. [Product guide](references/product.md)
2. **Bug** — reproduce first and treat fix ideas as clues. Stop before changing a public contract or after three identical failures. Fix the bug before adding a feature.
3. **Feature** — change behavior or product code, in `src/`, `app/`, `lib/`, or `packages/`.
4. **Small change** — docs, CI, config, lockfiles, or test upkeep with zero owned or product files. Confirm with `pdd status --changed` and `pdd owner`.

Ask only at material forks (API/schema, UX, security/data loss, or rework). Offer a **default** and say “Reply `ok` or override.” If headless, record the safest default.

## 1. Author in Prompt Space

Read the core guides below. Author `prompts/*.prompt.md`, card SVGs, `views/*.ui.svg`, `user_stories/*.md`, and scenario JSON. Write zero code (including `index.html` and `src/`). For bugs, capture defect and guard; if the prompt is right, record `Defect:` and `Not caught because:` and use Red→Green TDD.

## 2. Coordinate related artifacts

Lock contracts/IDs first (routes, ops, `Returns`, errors, storage ports, `Tag#id`, `state.*`, rules, criteria, `Owns`). For multi-part repos, run `pdd lint --contracts` before spawning and follow `pdd status --slices --json`:
- `serial` (1 prompt, no screen, or `<= 2` files): write everything yourself.
- `split` (**1-Wave Parallel Authoring** for single-screen UI / multi-artifact work, even in an empty repo): lock contract/IDs in Turn 1 and end the turn; in Turn 2 spawn 2 parallel workers with exclusive paths, contract, and guides — `Story+Tests` first (from contract, no mockup coordinates) + UI `Mockup` (`.ui.svg` in `prompts[/<part>]/views/`) — while you draft `prompts/*.prompt.md`.
- `slices` (`2+` ready): ALWAYS spawn 1 worker per `ready` slice heaviest-first (cap 5, `depth <= 1`), passing `brief` verbatim; never serialize.
Workers draft prompts+views, run `pdd lint --diff`, then write Stories+tests from PRD/contract (never prompt guesses); never spawn agents or edit Stage 0 / outside `Owns`. Wait without polling; run `pdd test --no-open` per slice as it lands; write Journeys once slices pass lint. No subagents? Run serially. [Product](references/product.md) · [Stories](references/stories.md)

## 3. Prove and review in Prompt Space

1. Run `pdd lint --fix` (skip `pdd lint --ai`). For multi-part or multi-prompt work only, also run 1 lean read-only review subagent (`contracts`, `coverage`, `security`) and fix material gaps before reporting done; skip the review subagent on 1-prompt apps (offline `pdd lint` already validates them). Chain `pdd draw --check` if needed.
2. Run `pdd test --jit [STORY...]` (or `pdd test --no-open` for non-interactive batches; never combine `--jit` with `--no-open` or `--journeys`). Inspect with `pdd test --read --details`. Fix exit `1` until green; after two service failures (exit `5`, server `4`, or unresolved `3`), stop and report under `Not proved:`.
3. Run the surface on the Interpreter with `pdd <PROMPT.md|STORY|.>`: `--cli`, `--serve [PORT]`, trailing `[ARGS...]` or `--page --tab call` for typed operations, and `--page` for UI. Keep session URLs private.
4. Do [reader review](references/review.md) and premise challenge where applicable; share diff, cases, and real results in one screen. Follow [approval/merge rules](references/prompting.md#5-expected-values-approvals-and-merges).

If only lint ran or Interpreter checks fail, stop and report unless the person opts out. Check `pdd request-access --status` if access fails; help run `gh auth login` and `pdd request-access`.

Move to Code Space on request once checks pass or the person opts out (“All the way” covers it once green). Pure code bugs and small changes skip separate approval if contracts hold; run applicable checks.

## 4. Build and verify in Code Space

Read [Verification](references/verification.md). Exercise the real surface, keep `verify.checks`, and map approved criteria 1:1 in native tests. Run `pdd lint --diff`, native tests, safe live checks (ask before personal credentials), `pdd prove`, and `pdd draw --check` if cards lack proof.

Verify trivial pure code fixes in-session with `pdd prove contrast --base REF --test CMD --expect TEXT`. For non-trivial changes, give a fresh verifier and blind read-only reviewer clean paths and zero builder chat. Report unavailable independent or live proof under `Not proved:`. [Blind review](references/review.md#4-blind-read-only-reviewer-brief-step-4)

Before committing, inspect `git status` and diff; pause on unrelated staged or mixed edits. If re-linting, chain `pdd lint --fix && git add <files> && git commit ...`. Stage named paths or hunks and commit in that turn. On publish, open one PR unless `Through: prompt-pr`.

## References

- [Prompting](references/prompting.md) and [Stories](references/stories.md) for every prompt and Story authoring task.
- [Product](references/product.md) for part boundaries, contracts, maps, and plans.
- [UI and screens](references/ui-and-screens.md) for `.ui.svg` mockups, responsive layout, events, and browser checks.
- [Ports and native code](references/ports-and-native.md) for CLI boundaries, external effects, adapters, and brownfield changes.
- [Story harnesses](references/story-harnesses.md) for seed worlds, simulation, faults, local proof (`--mock` to skip), and cross-space checks.
- [Verification](references/verification.md) for Code Space and [Review](references/review.md) for reader, premise, and blind checks.
