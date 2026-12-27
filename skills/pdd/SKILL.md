---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.2.11
---

# PDD

Prompts own behavior. Stories state outcomes. Checks supply evidence.

## 0. Orient

Run `pdd status --json` or inspect `prompts/`, `user_stories/`, `pdd.json`, and `AGENTS.md`. Suggest `pdd init` once if `has_pdd_block: false`; run it for new repos or on request.

Read prompts, code, and tests. Pick the first match:

1. **Product** — plan a multi-part roadmap within `## Boundaries`; link sections. [Product](references/product.md)
2. **Bug** — reproduce first; treat fix ideas as clues. Stop before changing a public contract or after 3 identical fails. Fix bugs before adding features.
3. **Feature** — change behavior or product code (`src/`, `app/`, `lib/`, `packages/`): update owning prompts and Stories/tests as needed without breaking existing Stories.
4. **Small change** — docs, CI, config, lockfiles, or test upkeep with zero owned/product files. Confirm via `pdd status --changed` and `pdd owner`.

Ask only at material forks (API/schema, UX, security/data loss, rework); offer a **default** (“Reply `ok` or override.”) or record the safest if headless.

## 1. Author in Prompt Space

Read core guides below. Author `prompts/*.prompt.md`, card SVGs, `views/*.ui.svg`, `user_stories/*.md`, and scenario JSON—zero code (including `index.html`, `src/`). For bugs, capture defect and guard; if the prompt holds, record `Defect:` and `Not caught because:` and use Red→Green TDD.

## 2. Coordinate related artifacts

Lock contracts/IDs first (routes, ops, `Returns`, errors, storage ports, `Tag#id`, `state.*`, rules, criteria, `Owns`). For multi-part repos, run `pdd lint --contracts` before spawning and follow `pdd status --slices --json`:
- `serial` (1 prompt, no screen, or `<= 2` files): write everything yourself.
- `split` (**1-Wave Parallel**, single-screen UI/multi-artifact, even in empty repo): lock contract/IDs and end Turn 1; in Turn 2 spawn 2 workers with exclusive paths, contract, and guides — `Story+Tests` first (from contract, no mockup coords) + `Mockup` (`prompts[/<part>]/views/*.ui.svg`) — while drafting `prompts/*.prompt.md`.
- `slices` (`2+` ready): ALWAYS spawn 1 worker per `ready` slice heaviest-first (cap 5, `depth <= 1`), passing `brief` verbatim; never serialize.
Workers draft prompts+views, run `pdd lint --diff`, then Stories+tests from PRD/contract (never guesses); never spawn agents or edit Stage 0/outside `Owns`. Wait without polling; per landed slice run `pdd test --no-open <slice Stories>`, route exit `1` in parallel + retry `--lf <slice Stories>` (Step 3 guards, `--read <BATCH>`), then write Journeys, rollup `pdd lint --fix`, and run `pdd test --affected --no-open` (or full `pdd test --no-open` if Stage 0/contracts changed) + `pdd test --journeys --no-open`. No subagents? Run serially. [Product](references/product.md) · [Stories](references/stories.md)

## 3. Prove and review in Prompt Space

1. Run `pdd lint --fix && pdd draw --check` (skip `pdd lint --ai`). On multi-prompt/multi-part work only, run 1 read-only review subagent (`contracts`, `coverage`, `security`) and fix gaps.
2. Run `pdd test --jit [STORY...]` (only `STORY`, `--offline`, `--json`) or `pdd test --no-open`; inspect/recover via `pdd test --read [BATCH] --details`. Fix exit `1` (parallel per slice; max 3 identical fails), iterate with `--no-open --lf <targets>`; if other Stories may be impacted, verify `pdd test --affected --no-open` (skip re-running when all Stories just passed; or rerun `--jit` Stories); after 2 service fails (exit `5`, server `4`, unresolved `3`), stop under `Not proved:`.
3. Run the surface via `pdd <PROMPT.md|STORY|.>` (`--cli`, `--serve [PORT]`, `[ARGS...]` or `--page --tab call` for ops, `--page` for UI; keep URLs private; in headless runs where all Stories already passed `pdd test`, skip interactive launch unless requested). Never rewrite passing prompts on surface fails; reopen item 2 only with a failing Story/`--screen` check, else stop after 2 fails per surface under `Not proved:`.
4. Do [reader review](references/review.md) and premise challenge where applicable; share diff, cases, and real results. Follow [approval/merge rules](references/prompting.md#5-expected-values-approvals-and-merges).

If only lint ran or checks stay failing/unproved, stop and report unless the person opts out. On access errors, check `pdd request-access --status`; help `gh auth login` + `pdd request-access`.

Move to Code Space on request once green or the person opts out (“All the way” covers it once green). Pure code bugs and small changes skip separate approval if contracts hold; run applicable checks.

## 4. Build and verify in Code Space

Read [Verification](references/verification.md). Exercise the real surface, keep `verify.checks`, map approved criteria 1:1 in native tests, and run `pdd lint --diff`, native tests, safe live checks (ask before personal creds), `pdd prove`, and `pdd draw --check` if cards lack proof.

Verify trivial pure code fixes in-session via `pdd prove contrast --base REF --test CMD --expect TEXT`. For non-trivial work, give a fresh verifier and blind read-only reviewer clean paths, zero builder chat; report missing proof under `Not proved:`. [Blind review](references/review.md#4-blind-read-only-reviewer-brief-step-4)

Before committing, check `git status`/diff (pause on unrelated staged or mixed edits); if re-linting, chain `pdd lint --fix && git add <files> && git commit ...`. Stage named paths/hunks and commit in that turn. On publish, open one PR unless `Through: prompt-pr`.

## References

- [Prompting](references/prompting.md) & [Stories](references/stories.md) — prompt and Story tasks.
- [Product](references/product.md) — part boundaries, contracts, maps, plans.
- [UI and screens](references/ui-and-screens.md) — `.ui.svg` mockups, layout, events, browser checks.
- [Ports and native code](references/ports-and-native.md) — CLI boundaries, external effects, adapters, brownfield.
- [Story harnesses](references/story-harnesses.md) — seed worlds, simulation, faults, `--live-local`, cross-space.
- [Verification](references/verification.md) (Code Space) & [Review](references/review.md) (reader, premise, blind).
