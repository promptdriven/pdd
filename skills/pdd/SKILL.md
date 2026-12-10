---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.1.68
---

# PDD

**Prompts** (`prompts/*.prompt.md`) are the source of truth for owned modules, **Stories** (`user_stories/*.md`) state observable behavior, and deterministic tools (`pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY>`, `pdd prove`) own the facts.

## Step 0 — Orient first and pick mode

1. Run `pdd status --json` (or inspect `prompts/`, `user_stories/`, `pdd.json`, `AGENTS.md`). Suggest `pdd init` once if `has_pdd_block` is `false`.
2. Pick mode in strict order (`product` → `bug` → `feature` → `small-change`):
   - **`product`** — Multi-part roadmap, `contracts/`, `product/plan.md`, or `product/architecture.md` ([references/product.md](references/product.md)). Stay inside `## Boundaries` and link `#section` anchors.
   - **`bug`** — Defect or broken behavior. Reproduce first; treat issue fix ideas as clues; stop and ask before changing a public contract or after 3 identical failures.
   - **`feature`** — New/changed behavior, or touching product code (`src/`, `app/`, `lib/`, `packages/`).
   - **`small-change`** *(last)* — Only when all touched paths are non-product (docs, CI, config, lockfiles, test maintenance) and `0` owned/product files change (`pdd status --changed` or `pdd owner`).
3. **Hybrid:** Bug + Feature → reproduce and fix the bug first, then clarify new behavior.

## Step 1 — Explore and clarify real forks

- Read code, prompts, tests, and ownership first; settle routine defaults silently.
- Skip questions when no consequential fork exists (API/schema, UX flow, security/data loss, major rework).
- Batch real forks with **bold defaults** (*"Reply `ok` for defaults, or override by number"*). Headless: pick the safest default and record it.

## Step 2 — Author Story, Prompt, and scenarios before code

- **Root fix + missing guard:** Fix both the defect and the test/guard that missed it.
- **Pure code bugs:** Check ownership; state `Defect:` and `Not caught because:`. If the prompt is right, skip Step 3's pause and go to Red→Green TDD.
- **Features & prompt bugs:** Load [references/prompting.md](references/prompting.md) and [references/stories.md](references/stories.md) (+ [product.md](references/product.md) for multi-part, [ui-and-screens.md](references/ui-and-screens.md) for UI). Keep **100% Truth** (`// Prompt: <path>` in first 4 KiB). Lock shared contracts first to fan out prompts, `.ui.svg` mockups, and Stories in parallel.

## Step 3 — Prove in Prompt Space, then pause for approval

Stay in Prompt Space by default for features and behavior changes until these checks finish and the person approves Code Space *(pure code bugs, `small-change`, explicit `"all the way"` with green checks, or explicit opt-out skip this pause)*:

1. **Lint:** Offline `pdd lint` and optional advisory `pdd lint --ai` (exits `0` on warnings).
2. **Test:** `pdd test --jit [STORY...]` with Node 22.16+; on exit `2` or `5`, fall back to plain `pdd test` (never jump to Code Space on `--jit` failure; inspect with `pdd test --read --details`).
3. **Run live on the Prompt Interpreter** *(every project type; keep URLs private)*:
   - CLI: `--cli` — HTTP: `--serve [PORT]` — Math/data: `pdd <PROMPT.md> [ARGS...]` or `--page --tab call` — UI: `--page` or `--serve [PORT]`
4. **Review:** Run the 30-second reader check in [references/review.md](references/review.md) (plus premise challenge for pricing, security, or multi-party prompts; skip on docs/UI/CRUD).
5. **Share & wait:** Show a 1-screen Story/cases summary with lint, test, and live run output, then wait for approval.

- **Two-strike stop:** If plain `pdd test` or a live run fails twice for a service reason (exit `5`, server `4`, unresolved `3`), pause in Prompt Space and report command, exit code, and sanitized error (`Not proved`). Keep repair loops for exit `1` failures.

## Step 4 — Build, prove the real user path, and verify

Load [references/verification.md](references/verification.md) before finalizing code:

- Exercise the real user surface (no mocked-only stubs), keep `verify.paths` current, and cover every Story criterion 1-to-1 in native tests (Red→Green TDD on bugs).
- Run `pdd lint --diff`, native tests, safe local live checks (ask before personal credentials), and **`pdd prove`**.
- **Independent check:** Trivial pure-code fixes with `pdd prove --base ... --expect ...` verify in-session; non-trivial changes use a Fresh Verifier (checks + break probe) and Blind Read-Only Reviewer ([references/review.md](references/review.md)).

## Rules that never bend

- Expected values come from the Story and the person — never weaken a test to pass.
- Approvals happen in chat or GitHub PR review — never invent a decision ([references/prompting.md §5](references/prompting.md#5-expected-values-approvals-and-merges)).
- Deliver **1 PR** (only exception: `Through: prompt-pr`). Merge only on explicit human request. Disclose `Not proved:` honestly.

## References (load strictly on demand)

| Need | File |
|---|---|
| Prompting rules, 100% Truth, headers, ports/CLI, `native-only`, approvals | [references/prompting.md](references/prompting.md) |
| Stories, scenario JSON, simulation bindings, operators, `--live-local` | [references/stories.md](references/stories.md) |
| Multi-part product maps, plans, topic contracts & `product/architecture.md` | [references/product.md](references/product.md) |
| UI screens: prose, `.ui.svg` mockups, timers, keys & live runs | [references/ui-and-screens.md](references/ui-and-screens.md) |
| Code Space: real user path, `pdd prove`, property checks & break probe | [references/verification.md](references/verification.md) |
| Reader check, `pdd lint --ai`, premise challenge, brownfield & blind review | [references/review.md](references/review.md) |
