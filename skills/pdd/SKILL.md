---
name: pdd
description: Prompt-driven development workflow. Use when planning a product, fixing a bug, adding a feature, or making a small non-product change in a repository that uses PDD.
metadata:
  pdd-skills: 0.1.68
---

# PDD

In PDD, **Prompts** (`prompts/*.prompt.md`) are the source of truth for owned modules, **Stories** (`user_stories/*.md`) state observable user behavior, and deterministic harness tools (`pdd lint`, `pdd test`, direct `pdd <PROMPT.md|STORY>`, `pdd prove`) own the facts while you own the method.

To start your coding agent through a PDD Cloud team account, run `pdd codex [ARGS...]`, `pdd claude [ARGS...]`, or `pdd agy [ARGS...]`. Put `--account LABEL` or `--pdd-help` first to use a wrapper option. The hyphen forms `pdd-codex`, `pdd-claude`, and `pdd-agy` still work.

## Step 0 — Orient first and pick mode

1. Run `pdd status --json` to inspect prompts, Stories, ownership, and `pdd.json` `verify.paths`. If `pdd` is not installed yet, inspect `prompts/`, `user_stories/`, `pdd.json`, and `CLAUDE.md`/`AGENTS.md` directly. Suggest `pdd init` once *after* delivering the first prompt-backed win when `has_pdd_block` is `false`.
2. Pick mode in strict fail-safe order (`product` → `bug` → `feature` → `small-change`):
   - **`product`** — Multi-part roadmap, shared `contracts/`, `product/plan.md`, or `product/architecture.md`. Load [references/product.md](references/product.md). Keep work inside the `## Boundaries` table and the architecture notes when they exist, and link contract sections, not whole files.
   - **`bug`** — Defect, stack trace, or broken existing product behavior/code.
   - **`feature`** — New or changed behavior, OR touching any product code (`src/`, `app/`, `lib/`, `packages/`), owned or unowned.
   - **`small-change`** *(strictly last)* — Allowed **only** when every touched path is non-product (docs, guides, specs, CI, config, lockfiles, test maintenance) **and** `0` prompt-owned or product-code files are touched (verify with `pdd status --changed` or `pdd owner`), including docs-only issues describing a defect.
3. **Hybrid rule:** Bug + Feature → reproduce and fix the defect first (`bug`), then clarify only the new behavior (`feature`).

## Step 1 — Explore and clarify consequential forks

- Read the relevant code, prompts, tests, and ownership *before* asking questions. Settle convention-decided details silently as stated defaults.
- Skip clarifying questions when there are no consequential forks (public API/schema, UX flow, security/data loss, or major rework).
- When real forks exist, batch them concisely with **bold recommended defaults** (*"Reply `ok` for defaults, or override by number"*). Keep interactive design checks brief (reserve deeper planning trees for `product`).
- **Interactive vs. headless:** Use structured question UI (`ask_question`, `AskUserQuestion`, `request_user_input`) only when available and interactive. In headless runs, follow any outer runner's escalation rules for real human blockers; for non-blocking defaults, choose the safest option and record it.

## Step 2 — Author Story, Prompt, and scenarios before code

- **Root fix + missing guard:** Always fix both the defect and the test or guard that missed it.
- **Pure code bugs:** Check ownership first and state `Defect:` and `Not caught because:`. If the owning prompt is already right (a pure code bug), skip Step 3's pre-code pause and go straight to Red→Green TDD (failing regression test on unpatched code → fix → pass).
- **Features and prompt bugs:** Load [references/prompting.md](references/prompting.md) and [references/stories.md](references/stories.md) on demand (plus [references/ports-and-cli.md](references/ports-and-cli.md) for external ports/CLIs, and [references/ui-and-screens.md](references/ui-and-screens.md) for UI screens). Write prompts in plain English (what and why, not how — no pseudocode; use a table or `flowchart TD` for 4+ branches).
- **Pure stateless quantitative & simulation prompts:** Author pure math, pricing, capacity, analytical, or simulation models (e.g., Monte Carlo) as pure stateless data-in → data-out operations (structured JSON input → JSON output, with parameters and seeded RNG passed explicitly as inputs rather than unnecessary CLI `argv` or fake file wrappers; see [references/prompting.md §3](references/prompting.md#3-dependency-declarations-and-kind-native-only)) so they stay simple and run fast directly in Prompt Space before deciding whether implementation code is needed.
- Keep **100% Truth**: an owned file's `.prompt.md` covers 100% of that file with a top-of-file `// Prompt: <path>` header (first 4 KiB, followed by a blank line). Hybrid brownfield PRs may pair clean PDD modules with surgical unowned legacy wiring verified natively.
- **Parallel authoring when work splits cleanly:** When authoring multiple independent files or parts and subagents are available, lock shared state/interface contracts and control IDs first, then fan out Prompts, `.ui.svg` mockups, and Stories + Scenario JSON in parallel.
- Run offline `pdd lint` first (chain `pdd status --files --json && pdd lint --local` in one shell call; once offline lint passes with `0` errors and no further checks are requested, commit/stop without snooping outside the repo or cosmetically reformatting valid JSON), optional advisory `pdd lint --ai` (exits `0` on AI warnings; inside `/pdd`, run `--ai-emit-pack` / `--ai-emit-verify` / `--ai-apply` with a native fresh read-only subagent instead of spawning nested CLIs), then run `pdd test --jit [STORY...]` when Node.js 22+ is available, or plain `pdd test` (inspect receipts with `pdd test --read --details`). Expected values come from the Story and the person — never weaken a criterion or test to force a pass.
- **Client JIT default with mandatory plain fallback:** When Node.js 22+ is available, prefer `pdd test --jit [STORY...]` by default (validated local artifacts run on this machine with 0 AI calls; uncompiled or edited operations fall back to the hosted interpreter, whose compile hints build local artifacts; `pdd jit status`, `pdd jit compile`, and `pdd test --jit --offline` inspect, precompile, or run local-only artifacts). If `pdd test --jit` exits `2` or `5` (e.g., no Node.js 22+ or no Runtime Client), **never jump to Code Space on a `--jit` failure — always fall back to plain `pdd test`**. If plain `pdd test` also fails or is blocked, pause in Prompt Space by default unless the person explicitly opts out.
- **Default PDD Simulator run (every project type — no UI needed):** After `pdd lint` and `pdd test` pass, run the prompt live in the **PDD Simulator** by default for *every* project type — no UI needed — and show real live output before asking to move to Code Space (unless the person explicitly opts out in settings or instructions): CLI projects (`pdd <PROMPT.md|STORY> --cli`), HTTP APIs (`pdd <PROMPT.md|STORY> --serve [PORT]`), pure math/data & typed prompts (direct `pdd <PROMPT.md> [ARGS...]`, or `pdd <PROMPT.md|STORY> --page` / `--tab call` for its Form tab), and UI screens (`pdd <PROMPT.md|STORY> --page` or `--serve [PORT]`). Keep Prompt Interpreter URLs private.
- **Two-strike service stop rule:** If plain `pdd test` (after any `--jit` fallback) or a PDD Simulator run fails twice for a non-prompt/service reason (exit `5` unavailable/auth/quota, unfixable server exit `4`, or unresolved exit `3` after `--read`), stop retrying, **pause in Prompt Space by default**, and report the block (command, exit code, and sanitized error; `Not proved`) rather than silently jumping to implementation code (the person can always explicitly opt out and ask to proceed to code). Keep normal repair loops for behavior failures (exit `1`) and fixable local scenario/lint refusals.

## Step 3 — Pre-code check, prompt approval, and 1 PR

- **Prompt-Space-first default:** By default for new features and behavior changes (unless the person explicitly opts out in settings or instructions), stay in Prompt Space until `pdd lint` passes, `pdd test` (`pdd test --jit` with mandatory plain `pdd test` fallback on exit `2`/`5`) passes, a live **PDD Simulator** run (works for every project type, no UI needed: `pdd <PROMPT.md|STORY> --cli`, `--serve`, direct `pdd <PROMPT.md> [ARGS...]`, or `--page` / `--tab call`) shows real live output, and the person approves moving into Code Space. Never jump to Code Space on a `--jit` failure; if plain `pdd test` or the Simulator is blocked, unavailable, or failing, pause in Prompt Space and report the block rather than silently jumping to implementation code — the person can always explicitly opt out. *(Pure code bugs whose owning prompt is already right and `small-change` skip this default pause.)*
- **Pre-code check:** Present a 1-screen plain-English Story/cases summary with the `pdd lint`, `pdd test`, and live **PDD Simulator** output (CLI `--cli`, HTTP `--serve`, pure math/data direct `pdd <PROMPT.md> [ARGS...]` / `--page`, or UI `--page`) before codegen unless the person explicitly opted out or said *"all the way"* and checks passed (pure code bugs and `small-change` skip this pause). For UI work, also see [references/ui-and-screens.md](references/ui-and-screens.md) for screen preview self-checks. For pricing/economic, security/auth, stateful multi-party, or external-assumption prompts, run [references/adversarial-audit.md](references/adversarial-audit.md) before codegen (skip on docs/UI/simple CRUD).
- Prompt approvals happen directly in chat or GitHub PR review — never invent a person's decision or auto-merge without explicit permission (see [references/prompting.md §5](references/prompting.md#5-expected-values-approvals-and-merges)).
- Deliver **1 PR** when authorized to open a PR (never 2 stacked PRs; the only exception is a multi-part product run using `Through: prompt-pr` / `pdd product start RUN --through prompt-pr`, which explicitly stages a prompt PR first). Never merge unless explicitly requested by the person.

## Step 4 — Build, prove the real user path, and verify

Load [references/verification.md](references/verification.md) before finalizing implementation and review (and, **Code Space / Step 4 only** — skip during Prompt Space authoring and UI-only screens — [references/formal.md](references/formal.md) whenever touching rules/state transitions, parsers/validators, auth/trust, math/metrics/money, locking/scheduling, `## Rules to check` / `## Domain decisions`, or formal-tested modules — zero-install seeded PRNG or finite grid by default; skip as `not-applicable` on docs/UI/glue/simple CRUD):

- **Prove the real user path:** Exercise the real user-facing surface (CLI subprocess, local server/browser, or real integration boundary — never mocked-only stubs) and keep `pdd.json` `verify.paths` current when adding or changing a surface.
- **Native tests:** Cover every Story criterion 1-to-1 in the repo's native runner (with unchanged-state checks on negative rules). Require Red→Green TDD on bug fixes.
- **Exit check:** Run offline `pdd lint --diff`, native tests, safe live local smoke checks (ask before touching personal credentials), and **`pdd prove`** (`Proved` / `Failed` / `Not proved`, including code-bound `Formal:` status). Always disclose `Not proved:` honestly.

## Independent verification (Step 4, scaled to risk)

- **Trivial interactive pure-code fix** (human reviewing a tiny diff with causal `pdd prove --base ... --expect ...` Red→Green): verify in the same session.
- **Normal or high-risk changes** (before finalizing Step 4 code or a PR on behavior/prompt edits, multi-file changes, security/state logic, or unattended builds): use a **writable Fresh Verifier** (runs real checks + Deliberate-Break Probe) and a **Blind Read-Only Reviewer** (strictly read-only; receives only clean file paths and Verifier/harness outputs — zero Builder chat history). Skip self-spawning during Step 2 prompt-only authoring or when an outer harness runs verification next.
- On hosts without subagents, run `pdd lint --diff` + `pdd prove` and disclose same-session verification honestly. Escalate to the human if repair loops do not converge.

## References (load strictly on demand)

| Need | File |
|---|---|
| Prompting rules, 100% Truth, `// Prompt:` headers, `native-only` specs, approvals | [references/prompting.md](references/prompting.md) |
| Stories, compact scenario JSON, targets, operators, schemas & budgets | [references/stories.md](references/stories.md) |
| Multi-part product maps, plans, contracts & `--through prompt-pr` | [references/product.md](references/product.md) |
| External fakes, DB/HTTP/CLI, `--live-local`, 3-Port Rule, telemetry & `pdd mcp` | [references/ports-and-cli.md](references/ports-and-cli.md) |
| UI screens: prose, `.ui.svg` mockups, timers, keys & previews | [references/ui-and-screens.md](references/ui-and-screens.md) |
| Native tests, Feature Map (`verify.paths`), `pdd prove` & Deliberate-Break Probe | [references/verification.md](references/verification.md) |
| **Code Space / Step 4 only** (skip during Prompt Space authoring and UI-only screens): code-bound formal verification (zero-install PRNG/grid default, 3-tier stack & mutation control) | [references/formal.md](references/formal.md) |
| Root-cause issue fixing, 10-line Fork Cards & real-artifact verification | [references/SOLVE.md](references/SOLVE.md) |
| Clean-context independent break-testing & 4-item evidence standard | [references/BREAK-IT.md](references/BREAK-IT.md) |
| **Review only** (skip during initial authoring): 12-rule prompt & Story review checklist | [references/PROMPT-REVIEW-RULES.md](references/PROMPT-REVIEW-RULES.md) |
| Adversarial & external-premise audit (abuse/arbitrage, baselines, provenance, kill criteria) | [references/adversarial-audit.md](references/adversarial-audit.md) |
| **Review / `pdd lint --ai` only** (skip during initial authoring): adaptive lint checklists | [contract](references/review/contract.md), [interfaces](references/review/interfaces.md), [trace](references/review/trace.md), [abuse](references/review/abuse.md), [design](references/review/design.md) |
