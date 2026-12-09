---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.1.67
---

# PDD

**Prompts** (`prompts/*.prompt.md`) are the truth for owned modules, **Stories** (`user_stories/*.md`) state observable behavior, and deterministic harness tools (`pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY>`, `pdd prove`) own the facts.

## Step 0 — Orient first and pick mode

1. Run `pdd status --json` (or inspect `prompts/`, `user_stories/`, `pdd.json`, `AGENTS.md` directly if `pdd` is not installed). Suggest `pdd init` once after the first win when `has_pdd_block` is `false`.
2. Pick mode in strict fail-safe order (`product` → `bug` → `feature` → `small-change`):
   - **`product`** — Multi-part roadmap, `contracts/`, `product/plan.md`, or `product/architecture.md` ([references/product.md](references/product.md)). Stay inside `## Boundaries` and link contract sections, not whole files.
   - **`bug`** — Defect or broken behavior. Reproduce first; treat issue fix ideas as clues, not orders; stop and ask before changing a public contract or after 3 failures of the same check.
   - **`feature`** — New/changed behavior, OR touching product code (`src/`, `app/`, `lib/`, `packages/`).
   - **`small-change`** *(last)* — Only when every touched path is non-product (docs, CI, config, lockfiles, test maintenance) and `0` owned or product files change (`pdd status --changed` or `pdd owner`).
3. **Hybrid rule:** Bug + Feature → reproduce and fix the defect first (`bug`), then clarify new behavior (`feature`).

## Step 1 — Explore and clarify real forks

- Read code, prompts, tests, and ownership first; settle routine defaults silently.
- Skip questions when no consequential fork exists (public API/schema, UX flow, security/data loss, major rework).
- Batch real forks with **bold defaults** (*"Reply `ok` for defaults, or override by number"*). Use question UI when interactive; in headless runs choose the safest non-blocking default and record it.

## Step 2 — Author Story, Prompt, and scenarios before code

- **Root fix + missing guard:** Fix both the defect and the test or guard that missed it.
- **Pure code bugs:** Check ownership and state `Defect:` and `Not caught because:`. If the owning prompt is already right, skip Step 3's pause and go straight to Red→Green TDD.
- **Features and prompt bugs:** Load [references/prompting.md](references/prompting.md) and [references/stories.md](references/stories.md) (+ [references/product.md](references/product.md) for multi-part products, [references/ui-and-screens.md](references/ui-and-screens.md) for UI screens). Keep **100% Truth** (`// Prompt: <path>` header in first 4 KiB).

## Step 3 — Prove in Prompt Space, then pause for approval

Stay in Prompt Space by default for features and behavior changes until these five checks finish and the person approves moving to Code Space *(pure code bugs, `small-change`, explicit `"all the way"` with green checks, or explicit user opt-out skip this pause)*:

1. **Lint:** Run offline `pdd lint` and optional advisory `pdd lint --ai` (exits `0` on warnings).
2. **Test:** Run `pdd test --jit [STORY...]` when Node.js 22+ is available; on exit `2` or `5`, fall back to plain `pdd test` (never jump to Code Space on `--jit` failure; inspect with `pdd test --read --details`).
3. **Run live in the PDD Simulator** *(every project type; keep Interpreter URLs private)*:
   - CLI: `--cli` — HTTP API: `--serve [PORT]` — Pure math/data: `pdd <PROMPT.md> [ARGS...]` or `--page --tab call` — UI screen: `--page` or `--serve [PORT]`
4. **Review:** Run the 30-second reader check in [references/review.md](references/review.md) (plus the external-premise challenge there for pricing, security, or multi-party prompts; skip on docs/UI/CRUD).
5. **Share & wait:** Show a 1-screen plain-English Story/cases summary with lint, test, and Simulator output, then wait for approval.

- **Two-strike service stop:** If plain `pdd test` or the Simulator fails twice for a service reason (exit `5`, server exit `4`, unresolved exit `3`), stop, stay in Prompt Space, and report command, exit code, and sanitized error (`Not proved`). Keep repair loops for exit `1` behavior failures and fixable scenario/lint refusals.

## Step 4 — Build, prove the real user path, and verify

Load [references/verification.md](references/verification.md) before finalizing code:

- Exercise the real user surface (never mocked-only stubs), keep `verify.paths` current, and cover every Story criterion 1-to-1 in native tests (Red→Green TDD on bugs).
- Run `pdd lint --diff`, native tests, safe local live checks (ask before personal credentials), and **`pdd prove`**.
- **Independent check by risk:** Trivial pure-code fixes with `pdd prove --base ... --expect ...` may verify in-session; non-trivial changes use a writable Fresh Verifier (real checks + Deliberate-Break Probe) and a Blind Read-Only Reviewer ([references/review.md](references/review.md)).

## Rules that never bend

- Expected values come from the Story and the person — never weaken a test to force a pass.
- Approvals happen in chat or GitHub PR review — never invent a decision ([references/prompting.md §5](references/prompting.md#5-expected-values-approvals-and-merges)).
- Deliver **1 PR** (only exception: `Through: prompt-pr`). Merge only on explicit human request. Disclose `Not proved:` honestly.

## References (load strictly on demand)

| Need | File |
|---|---|
| Prompting rules, 100% Truth, `// Prompt:` headers, ports/CLI, `native-only`, approvals | [references/prompting.md](references/prompting.md) |
| Stories, compact scenario JSON, simulation bindings, targets, operators, `--live-local` | [references/stories.md](references/stories.md) |
| Multi-part product maps, plans, topic contracts & `product/architecture.md` | [references/product.md](references/product.md) |
| UI screens: prose, `.ui.svg` mockups, timers, keys & previews | [references/ui-and-screens.md](references/ui-and-screens.md) |
| Code Space: real user path, `pdd prove`, property checks & Deliberate-Break Probe | [references/verification.md](references/verification.md) |
| Reader check, `pdd lint --ai`, external-premise challenge & read-only reviewer brief | [references/review.md](references/review.md) |
