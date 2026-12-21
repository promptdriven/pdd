---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.2.7
---

# PDD

**Prompts** (`prompts/*.prompt.md`) own behavior, **Stories** (`user_stories/*.md`) state outcomes, tools (`pdd lint`, `pdd test`, `pdd <PROMPT.md|STORY>`, `pdd prove`) own facts.

## Step 0 - Orient & mode

1. Run `pdd status --json` (or inspect `prompts/`, `user_stories/`, `pdd.json`, `AGENTS.md`). Existing repos: suggest `pdd init` (no flags) once if `has_pdd_block` is `false`; run directly only if requested/new.
2. Pick mode in strict order (`product` → `bug` → `feature` → `small-change`):
   - **`product`** - Multi-part roadmap, `contracts/`, `product/plan.md`, `product/architecture.md` (`product.md`); stay in `## Boundaries`, link `#section`.
   - **`bug`** - Broken behavior. Reproduce first; fix ideas are clues; stop before changing a public contract or after 3 identical failures.
   - **`feature`** - New/changed behavior or product code (`src/`, `app/`, `lib/`, `packages/`).
   - **`small-change`** *(last)* - Non-product paths (docs, CI, config, lockfiles, test upkeep), `0` owned/product files (`pdd status --changed`, `pdd owner`).
3. **Hybrid:** Bug + Feature → reproduce/fix bug first, then clarify new behavior.

## Step 1 - Explore & forks

- Read code, prompts, tests, ownership; settle routine defaults silently.
- Ask only on real forks (API/schema, UX, security/data loss, rework) with **bold defaults** (*"Reply `ok` or override"*); headless: safest default, note it.

## Step 2 - Author Prompt Space first (zero code)

- **Prompt Space only:** Zero code (`index.html`, `src/`) pre-approval; deliver `prompts/*.prompt.md`, `.prompt.svg` (`pdd draw`), `views/*.ui.svg` (UI), `user_stories/*.md`, `tests/<story>.json`.
- **Bugs:** Fix defect + guard. If prompt is right, state `Defect:`/`Not caught because:`, use Red→Green TDD.
- **Read guides first:** `prompting.md`, `stories.md` (+ `product.md` multi-part, `ui-and-screens.md` UI); **100% Truth** (`// Prompt: <path>` in top 4 KiB).
- **1-Wave Parallel Authoring:** Spawn subagents for new UI or multi-artifact/screen/part work (skip: 1-file/tiny fix/1-file CLI/unavailable; if skipped: 1→prompts→mockups→Stories/tests):
  1. **Setup & contract** *(always; 1 short turn; reuse existing)*: dirs, contracts/plan (multi-part), `product/design.md` (2+ screens); lock paths, routes, ops, ports, errors, `Tag#id`s, `state.*`, exact rule phrasing, values/labels, named criteria — **end that turn** (never fuse contracts + all screen prompts into 1 serial turn).
  2. **Wave (next turn, no mid-run chat):** Exclusive ownership (keep unrelated edits) + contract + guide path (workers read unless full text in context); in 1 parallel batch (async if supported), **spawn Story+Tests first** (critical path; contract-only, no SVG coords) + UI **Mockup**(s) alongside `prompts/*.prompt.md` (never weaken checks/mockups):
     - **Story+Tests** *(if needed; 1 per Story+test JSON if 2+ Stories)*: `user_stories/<story>.md`, `tests/<story>.json` (or `test/`/`tests/runtime/`).
     - **Mockup** *(UI; 1 per screen/mockup group if 2+ screens)*: `views/*.ui.svg` beside prompt (`prompts[/<part>]/views/`) matching contract.
  3. **Wait & integrate:** Wait after prompts (no polling/early lint; on fail/timeout, confirm stopped/isolated & inspect edits before recovery, else stop/report), reconcile IDs/rules/values vs contract (escalate conflicts), run `pdd lint --fix`.

## Step 3 - Prove in Prompt Space & approve

No code until checks pass & Code Space approved *(pure code bugs, `small-change`, `"all the way"` if green, or opt-out skip approval only; run checks)*:

1. **Draw & lint:** `pdd lint --fix` (`pdd draw --check` verifies; optional `--ai`; reuse if unchanged). Lint-only: stop/report unproved. Local commit: `git status` + diff (pause on unrelated staged/mixed edits), then chain `pdd lint --fix && git add <files> && git commit ...` (no commit-only turn; intended files/hunks only, never `-A`).
2. **Test:** `pdd test --jit [STORY...]` (Node 22.16+); exit `2`/`5` → `pdd test` (never code on failure; `pdd test --read --details`).
3. **Interpreter** *(private URLs)*: `pdd <PROMPT.md>` (`--cli`, `--serve [PORT]`, `[ARGS...]`/`--page --tab call`, `--page` UI).
4. **Review & wait:** 30s reader check (`review.md`; premise check: pricing/security/multi-party), 1-screen summary, wait.
- **Two-strike stop:** On 2 service failures (exit `5`, server `4`, unresolved `3`), pause; report cmd, exit, sanitized error (`Not proved`). Repair exit `1`.

## Step 4 - Build, prove, verify

Load `verification.md` first:

- Exercise real surface, update `verify.checks`, cover each Story criterion 1-to-1 natively (Red→Green TDD on bugs).
- Run `pdd draw --check`, `pdd lint --diff`, native tests, safe local live checks (ask before creds), **`pdd prove`**.
- **Independent check:** Trivial pure-code fixes (`pdd prove contrast --base ... --test "<cmd>" --expect ...`) verify in-session; non-trivial: Fresh Verifier + Blind Read-Only Reviewer (`review.md`; if disallowed/unavailable, disclose `Not proved`).

## Rules that never bend

- Expected values come from Story/person — never weaken tests.
- Approvals happen in chat or GitHub PR review — never invent decisions ([prompting.md §5](references/prompting.md#5-expected-values-approvals-and-merges)).
- Deliver **1 PR** (`Through: prompt-pr` exempt). Merge only on explicit human request. Disclose `Not proved:` honestly.

## References (load strictly on demand)

- [prompting](references/prompting.md): 100% Truth, headers, ports/CLI, `native-only`
- [stories](references/stories.md): scenarios, sim, operators, `--live-local`
- [product](references/product.md): multi-part maps, plans, contracts, arch
- [ui-and-screens](references/ui-and-screens.md): UI prose, `.ui.svg`, timers, keys, live
- [verification](references/verification.md): Code Space, `pdd prove`, properties, break
- [review](references/review.md): reader, `--ai`, premise, brownfield
