---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.2.5
---

# PDD

**Prompts** (`prompts/*.prompt.md`) own behavior, **Stories** (`user_stories/*.md`) state outcomes, tools (`pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY>`, `pdd prove`) own facts.

## Step 0 - Orient & mode

1. **1-Turn Orient (parallel; never split):**
   - `[ -z "$(ls -A | grep -Fvx .git)" ] && pdd init; pdd status --json` (no flags; also init if requested; existing: suggest once if `has_pdd_block: false`; or inspect `prompts/`, `user_stories/`, `pdd.json`, `AGENTS.md`).
   - Read `references/` for request: `prompting.md`, `stories.md` if authoring (+ `ui-and-screens.md`/`product.md` if UI/multi-part); re-read only if context is lost.
2. Pick mode in strict order (`product` → `bug` → `feature` → `small-change`):
   - **`product`** - Multi-part roadmap, `contracts/`, `product/plan.md`, `product/architecture.md`; stay in `## Boundaries`, link `#section`.
   - **`bug`** - Broken behavior. Reproduce first; fix ideas are clues; stop before changing a public contract or after 3 identical failures.
   - **`feature`** - New/changed behavior or product code (`src/`, `app/`, `lib/`, `packages/`).
   - **`small-change`** *(last)* - Non-product paths (docs, CI, config, lockfiles, test upkeep), `0` owned/product files (`pdd status --changed`, `pdd owner`).
3. **Hybrid:** Bug + Feature → reproduce/fix bug first, then clarify new behavior.

## Step 1 - Explore & forks

- Read code, prompts, tests, ownership; settle routine defaults silently.
- Ask only on real forks (API/schema, UX, security/data loss, rework) with **bold defaults** (*"Reply `ok` or override"*); headless: safest default, note it.

## Step 2 - Author Prompt Space first (zero code)

- **Prompt Space only:** Zero code (`index.html`, `src/`) pre-approval. Deliver `prompts/*.prompt.md`, `.prompt.svg` (`pdd draw`), `views/*.ui.svg` (UI), `user_stories/*.md`, `tests/<story>.json`.
- **Bugs:** Fix defect + guard. If prompt is right, state `Defect:`/`Not caught because:`, use Red→Green TDD.
- **100% Truth:** `// Prompt: <path>` in top 4 KiB; reuse Step 0 guides (load newly needed).
- **1-Wave Parallel Authoring:** Spawn subagents for new UI or multi-artifact/part work (skip if 1-file, small bugfix/CLI, or unavailable/disallowed; when skipped, do 1 then prompts→mockups→Stories/tests):
  1. **Setup & contract** *(always; reuse existing)*: dirs, contracts/plan (multi-part), `product/design.md` (2+ screens); lock paths, ops, ports, errors, `Tag#id`s, `state.*`, rules, values/labels, named criteria.
  2. **Wave (no mid-run chat):** Exclusive ownership (keep unrelated edits) + contract + guide path (workers read it unless full current text is in their context); spawn together (async if supported) while writing `prompts/*.prompt.md`:
     - **Story+Tests** *(if needed; from contract)*: `user_stories/*.md`, `tests/<story>.json` (or `test/`/`tests/runtime/`).
     - **Mockup** *(UI)*: `views/*.ui.svg` next to prompt (`prompts/views/` or `prompts/<part>/views/`) matching contract.
  3. **Wait & integrate:** Wait after writing prompts (no polling/early lint; on fail/timeout, confirm stopped/isolated & inspect edits before recovery, else stop & report), reconcile IDs/rules/values vs contract (escalate conflicts), run `pdd draw && pdd lint`.

## Step 3 - Prove in Prompt Space & approve

No code until checks pass & Code Space approved *(pure code bugs, `small-change`, `"all the way"` if green, or opt-out skip only approval — run applicable checks)*:

1. **Draw & lint:** `pdd draw && pdd lint` (`pdd draw --check` verifies; optional `--ai`; reuse if unchanged). Lint-only: stop & report unproved. If committing: `git status` + diff, stage/commit intended PDD files/hunks only (never `-A`; pause on unrelated staged/mixed edits).
2. **Test:** `pdd test --jit [STORY...]` (Node 22.16+); exit `2`/`5` → `pdd test` (never code on failure; `pdd test --read --details`).
3. **Interpreter** *(private URLs)*: `pdd <PROMPT.md>` (`--cli`, `--serve [PORT]`, `[ARGS...]`/`--page --tab call`, `--page` UI).
4. **Review & wait:** 30s reader check ([review.md](references/review.md); premise check: pricing/security/multi-party), 1-screen summary, wait.
- **Two-strike stop:** On 2 service failures (exit `5`, server `4`, unresolved `3`), pause; report cmd, exit, sanitized error (`Not proved`). Repair exit `1`.

## Step 4 - Build, prove, verify

Load [verification.md](references/verification.md) first:

- Exercise real surface, update `verify.checks`, cover each Story criterion 1-to-1 natively (Red→Green TDD on bugs).
- Run `pdd draw --check`, `pdd lint --diff`, native tests, safe local live checks (ask before creds), **`pdd prove`**.
- **Independent check:** Trivial pure-code fixes (`pdd prove contrast --base ... --test "<cmd>" --expect ...`) verify in-session; non-trivial: Fresh Verifier + Blind Read-Only Reviewer ([review.md](references/review.md); if disallowed/unavailable, disclose `Not proved`).

## Rules that never bend

- Expected values come from Story/person — never weaken tests.
- Approvals happen in chat or GitHub PR review — never invent decisions ([prompting.md §5](references/prompting.md#5-expected-values-approvals-and-merges)).
- Deliver **1 PR** (`Through: prompt-pr` exempt). Merge only on explicit human request. Disclose `Not proved:` honestly.

## References (load strictly on demand)

| Need | File |
|---|---|
| Prompting, 100% Truth, headers, ports/CLI, `native-only` | [prompting.md](references/prompting.md) |
| Stories, scenarios, sim, operators, `--live-local` | [stories.md](references/stories.md) |
| Multi-part maps, plans, contracts, arch | [product.md](references/product.md) |
| UI prose, `.ui.svg`, timers, keys, live | [ui-and-screens.md](references/ui-and-screens.md) |
| Code Space, `pdd prove`, properties, break | [verification.md](references/verification.md) |
| Reader, `--ai`, premise, brownfield, review | [review.md](references/review.md) |
