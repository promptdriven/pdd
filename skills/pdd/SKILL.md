---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.2.2
---

# PDD

**Prompts** (`prompts/*.prompt.md`) own behavior, **Stories** (`user_stories/*.md`) state observable outcomes, and deterministic tools (`pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY>`, `pdd prove`) own the facts.

## Step 0 — Orient first and pick mode

1. Run `pdd status --json` (or inspect `prompts/`, `user_stories/`, `pdd.json`, `AGENTS.md`). Suggest `pdd init` once if `has_pdd_block` is `false`.
2. Pick mode in strict order (`product` → `bug` → `feature` → `small-change`):
   - **`product`** — Multi-part roadmap, `contracts/`, `product/plan.md`, or `product/architecture.md` ([product.md](references/product.md)). Stay inside `## Boundaries` and link `#section` anchors.
   - **`bug`** — Broken behavior. Reproduce first; treat fix ideas as clues; stop before changing a public contract or after 3 identical failures.
   - **`feature`** — New/changed behavior, or touching product code (`src/`, `app/`, `lib/`, `packages/`).
   - **`small-change`** *(last)* — Non-product paths only (docs, CI, config, lockfiles, test upkeep), `0` owned/product files changed (`pdd status --changed` / `pdd owner`).
3. **Hybrid:** Bug + Feature → reproduce and fix the bug first, then clarify new behavior.

## Step 1 — Explore and clarify real forks

- Read code, prompts, tests, and ownership first; settle routine defaults silently.
- Ask only on consequential forks (API/schema, UX flow, security/data loss, major rework), batched with **bold defaults** (*"Reply `ok` or override by number"*). Headless: pick the safest default and record it.

## Step 2 — Author Prompt Space first (zero implementation code)

- **Prompt Space only:** Write **zero** implementation code (`index.html`, `src/`, etc.) before Step 3 approval. Deliver `prompts/*.prompt.md`, `.prompt.svg` (`pdd draw`), `views/*.ui.svg` (UI screens), `user_stories/*.md`, and paired `tests/<story>.json`.
- **Bugs:** Fix defect + missing guard. If the prompt is right, state `Defect:` + `Not caught because:` and go straight to Red→Green TDD.
- **Read guides before writing any prompt or test:** [prompting.md](references/prompting.md) + [stories.md](references/stories.md) (+ [product.md](references/product.md) multi-part, [ui-and-screens.md](references/ui-and-screens.md) UI). Keep **100% Truth** (`// Prompt: <path>` in first 4 KiB).
- **3-Lane Parallel Authoring** *(if subagents are unavailable, run the lanes in order)*:
  1. **Lock shared contract:** Op names, error codes, `Tag#id`s, `state.*` (`contracts/*.md` + `product/plan.md` for multi-part, `product/design.md` for 2+ screens, or a ~10-line spec for 1-screen apps).
  2. **Fan out 3 lanes:** (1) `prompts/*.prompt.md`, (2) `views/*.ui.svg` (UI screens), (3) `user_stories/*.md` then `tests/<story>.json` sequentially in one subagent so ACs and assertions stay aligned.
  3. **Verify:** Run `pdd draw` + `pdd lint`.

## Step 3 — Prove in Prompt Space, then stop for approval

Stay strictly in Prompt Space — write no implementation code until checks pass and the person approves Code Space *(pure code bugs, `small-change`, explicit `"all the way"` with green checks, or opt-out skip this pause)*:

1. **Draw & lint:** Run `pdd draw` (check with `pdd draw --check`), offline `pdd lint`, and optional `pdd lint --ai`. If asked to stop after `pdd lint`, commit Prompt Space files and stop.
2. **Test:** `pdd test --jit [STORY...]` (Node 22.16+); on exit `2`/`5`, fall back to `pdd test` (never jump to Code Space on `--jit` failure; inspect via `pdd test --read --details`).
3. **Prompt Interpreter** *(private URLs)*: `pdd <PROMPT.md>` with `--cli`, `--serve [PORT]`, `[ARGS...]`/`--page --tab call`, or `--page` (UI).
4. **Review & wait:** 30s reader check ([review.md](references/review.md); premise challenge for pricing/security/multi-party), share 1-screen summary, wait.
- **Two-strike stop:** On 2 service failures (exit `5`, server `4`, unresolved `3`), pause in Prompt Space and report command, exit code, and sanitized error (`Not proved`). Keep repair loops for exit `1`.

## Step 4 — Build, prove the real user path, and verify

Load [verification.md](references/verification.md) before finalizing code:

- Exercise the real user surface, keep `verify.checks` current, and cover every Story criterion 1-to-1 in native tests (Red→Green TDD on bugs).
- Run `pdd draw --check`, `pdd lint --diff`, native tests, safe local live checks (ask before personal creds), and **`pdd prove`**.
- **Independent check:** Trivial pure-code fixes (`pdd prove contrast --base ... --test "<cmd>" --expect ...`) verify in-session; non-trivial changes use a Fresh Verifier + Blind Read-Only Reviewer ([review.md](references/review.md)).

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
