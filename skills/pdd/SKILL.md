---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.1.68
---

# PDD

**Prompts** (`prompts/*.prompt.md`) own behavior, **Stories** (`user_stories/*.md`) state observable outcomes, and deterministic tools (`pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY>`, `pdd prove`) own the facts.

## Step 0 — Orient first and pick mode

1. Run `pdd status --json` (or inspect `prompts/`, `user_stories/`, `pdd.json`, `AGENTS.md`). Suggest `pdd init` once if `has_pdd_block` is `false`.
2. Pick mode in strict order (`product` → `bug` → `feature` → `small-change`):
   - **`product`** — Multi-part roadmap, `contracts/`, `product/plan.md`, or `product/architecture.md` ([references/product.md](references/product.md)). Stay inside `## Boundaries` and link `#section` anchors.
   - **`bug`** — Broken behavior. Reproduce first; treat fix ideas as clues; stop before changing a public contract or after 3 identical failures.
   - **`feature`** — New/changed behavior, or touching product code (`src/`, `app/`, `lib/`, `packages/`).
   - **`small-change`** *(last)* — Non-product paths only (docs, CI, config, lockfiles, test maintenance), `0` owned/product files changed (`pdd status --changed` / `pdd owner`).
3. **Hybrid:** Bug + Feature → reproduce and fix the bug first, then clarify new behavior.

## Step 1 — Explore and clarify real forks

- Read code, prompts, tests, and ownership first; settle routine defaults silently.
- Ask only on consequential forks (API/schema, UX flow, security/data loss, major rework), batched with **bold defaults** (*"Reply `ok` for defaults, or override by number"*). Headless: pick the safest default and record it.

## Step 2 — Author Story, Prompt, and scenarios before code

- **Root fix + missing guard:** Fix both the defect and the guard that missed it.
- **Pure code bugs:** Check ownership; state `Defect:` and `Not caught because:`. If the prompt is right, skip Step 3's pause and go to Red→Green TDD.
- **Features & prompt bugs:** Load [references/prompting.md](references/prompting.md) + [references/stories.md](references/stories.md) (+ [product.md](references/product.md) multi-part, [ui-and-screens.md](references/ui-and-screens.md) UI — keep `.ui.svg` mockups ON). Keep **100% Truth** (`// Prompt: <path>` in first 4 KiB).
- **3-Lane Parallel Authoring** *(fall back sequentially without subagents)*:
  1. **Lock shared contract:** Lock op names, error codes, `Tag#id`s, `state.*`, and `product/design.md` (via `contracts/*.md` + `product/plan.md`, or a ~10-line spec on 1-screen apps).
  2. **Fan out 3 lanes simultaneously:**
     - **Lane 1:** Prompts (`prompts/*.prompt.md`)
     - **Lane 2:** `.ui.svg` mockups (`views/*.ui.svg`, ON for UI screens)
     - **Lane 3:** Stories then Tests sequentially inside one subagent so ACs and assertions never drift
  3. **Verify cross-lane:** Parent runs `pdd draw` (~10ms) + `pdd lint` (<200ms).

## Step 3 — Prove in Prompt Space, then pause for approval

Stay in Prompt Space for features/behavior changes until checks pass and the person approves Code Space *(pure code bugs, `small-change`, explicit `"all the way"` with green checks, or opt-out skip this pause)*:

1. **Draw & lint:** Run `pdd draw` (check with `pdd draw --check`), offline `pdd lint`, and optional `pdd lint --ai`.
2. **Test:** `pdd test --jit [STORY...]` (Node 22.16+); on exit `2`/`5`, fall back to plain `pdd test` (never jump to Code Space on `--jit` failure; inspect via `pdd test --read --details`).
3. **Run live on Prompt Interpreter** *(private URLs)*: `pdd <PROMPT.md>` with `--cli` (CLI), `--serve [PORT]` (HTTP), `[ARGS...]`/`--page --tab call` (data), or `--page` (UI).
4. **Review & wait:** 30s reader check ([references/review.md](references/review.md); plus premise challenge for pricing/security/multi-party), share 1-screen Story/cases + lint/test/live summary, then wait for approval.
- **Two-strike stop:** On 2 service failures (exit `5`, server `4`, unresolved `3`), pause in Prompt Space and report command, exit code, and sanitized error (`Not proved`). Keep repair loops for exit `1`.

## Step 4 — Build, prove the real user path, and verify

Load [references/verification.md](references/verification.md) before finalizing code:

- Exercise the real user surface, keep `verify.paths` current, and cover every Story criterion 1-to-1 in native tests (Red→Green TDD on bugs).
- Run `pdd draw --check`, `pdd lint --diff`, native tests, safe local live checks (ask before personal creds), and **`pdd prove`**.
- **Independent check:** Trivial pure-code fixes (`pdd prove --base ... --test "<cmd>" --expect ...`) verify in-session; non-trivial changes use a Fresh Verifier + Blind Read-Only Reviewer ([references/review.md](references/review.md)).

## Rules that never bend

- Expected values come from the Story/person — never weaken a test to pass.
- Approvals happen in chat or GitHub PR review — never invent decisions ([prompting.md §5](references/prompting.md#5-expected-values-approvals-and-merges)).
- Deliver **1 PR** (exception: `Through: prompt-pr`). Merge only on explicit human request. Disclose `Not proved:` honestly.

## References (load strictly on demand)

| Need | File |
|---|---|
| Prompting, 100% Truth, headers, ports/CLI, `native-only`, approvals | [prompting.md](references/prompting.md) |
| Stories, scenario JSON, simulation bindings, operators, `--live-local` | [stories.md](references/stories.md) |
| Multi-part product maps, plans, topic contracts & `product/architecture.md` | [product.md](references/product.md) |
| UI screens: prose, `.ui.svg` mockups, timers, keys & live runs | [ui-and-screens.md](references/ui-and-screens.md) |
| Code Space: real user path, `pdd prove`, property checks & break probe | [verification.md](references/verification.md) |
| Reader check, `pdd lint --ai`, premise challenge, brownfield & blind review | [review.md](references/review.md) |
