# Whole products, PRDs, and multi-part contracts

Use this guide FIRST whenever building a **whole product**, authoring from a **PRD or requirements spec**, or coordinating **two or more runtime parts** (for example: UI client + backend server, CLI + background daemon/service + integrations, or app + media/worker pipeline).

- **One small single-surface app or feature** (a game, utility, or single-prompt module with no PRD): skip this guide and write prompts, Stories, and tests directly (add `product/design.md` only for 2+ screens).
- **Full product, PRD, or multi-part system:** give every independent runtime tier its own folder (`prompts/<part>/`) and lock Stage 0 architecture and contracts before writing feature prompts. Never collapse a server, relay, daemon, agent/worker tier, or integration boundary into a single giant UI or CLI prompt.

## 1. Sizing, granularity, and coverage

- **Keep the PDD root at the repository root** (`product/`, `contracts/`, `prompts/<part>/`, `user_stories/`, `tests/` alongside `pdd.json` / `pdd init`), unless the repository already has an initialized PDD project in a subdirectory.
- **Full PRD coverage (zero toy subsets):** Map **every** numbered requirement, capability area, user loop, actor workflow, refusal/safety limit, and screen in the PRD to owning `.prompt.md` files and `CORE` Stories in `product/map.md`. Author `should` requirements deterministically in the owning slice by default; mark `LATER` only for explicitly deferred or genuinely out-of-scope sections. Never ship a 1–3 prompt summary of a full PRD.
- **Cohesive module granularity (`~3–10 KB` per prompt):** Split each part into single-responsibility `.prompt.md` modules along clear domain, state, or screen boundaries rather than cramming many capabilities into oversized monoliths.
- **Separate domain contracts (`contracts/`):** Author one focused topic contract per major domain area (`contracts/<topic>.md`, typically 3–6 topic files for a full product) plus `contracts/world.md` and `contracts/seed-world.json`. Parts share contracts, never internal implementation details.

## 2. Stage 0: map, plan, contracts, and architecture (lock & freeze first)

Author Stage 0 completely before spawning slice workers:

- **`product/map.md`:** `# <Product>: map`, `Sentence: "..."`, `Size: small|medium|large (N CORE Stories, M parts)`. Tables:
  - `## Parts` (`Part | Folder | What it is` — state UI vs headless; only UI parts get screens and `.ui.svg` mockups).
  - `## Screens` *(UI parts only: `Screen | Part | Purpose | States | Drawing` with relative `.ui.svg` links)*.
  - `## Stories` (`Id | Part | Story | Tag` — plain customer outcomes `As a <person>, I want ..., so that ...`; give each distinct user workflow its own concise Story of 2–6 criteria rather than packing unrelated workflows into one mega-Story; every requested capability gets a `CORE` owner, never component-plumbing Stories).
  - `## Journeys` (`Id | Journey | Stories` — end-to-end flows crossing parts).
  - `## Questions` (leave unanswered choices blank with `Recommendation` + `Example`), optional `## Rules to check`. Example: [map.md](../examples/multi-part/product/map.md).
- **`product/plan.md`:** `# <Product>: plan`, with:
  - `## Boundaries` (`From | To | What crosses | Contract` in connection-open direction, plain words, linking topic contracts).
  - `## Runs` (`Run | Part | Slice | Stories | Needs | Owns` — independent parts use `Needs: —`; split large parts with `>= 5` Stories or `>= 3` prompts into up to 5 concurrent slices with **disjoint `Owns` paths** that never claim Stage 0 files `product/`, `contracts/`, `pdd.json`).
  - `## Prompts` (checkable `.prompt.md` modules per part, `kind: native-only` boundary specs, startup wiring).
  - `## Traceability` (`Clause | Priority | Parts | Prompt | Story:Criterion | Level`) mapping **every** PRD requirement and concrete sub-detail (limits, timers, warnings, refusal copy, edge states) to both an owning prompt and a tested `Story:Criterion` (`Simulated` or `Deferred-native`; zero prose-only rules).
- **`contracts/`:** 3–8 entities per `contracts/<topic>.md` with `Owner:`, compact Mermaid `erDiagram` under `## Entity map` (key fields only, `--` embedded, `..` refs), `## Records` (`Writer: <part>.`), and `## Messages` (`Field | Type | Req | Rules`). Keep `contracts/world.md` (`## Who writes what` with one writer per key, shared port/state table, and `## Contract files`) plus `contracts/seed-world.json`.
- **`product/architecture.md`:** Diagram-first overview: `## System overview` (2–4 plain sentences + Mermaid `flowchart LR` matching `## Boundaries`, `<= 12` nodes, avoid `end` as a node ID), `## Journeys`, and `## Design rules`. For 2+ screens, also add a ~25–30 line `product/design.md` linked from UI screen prompts under `## Dependencies`.

Link runnable peer prompts under `## Dependencies` so cross-part calls execute live; reserve `## External ports` for external systems. **Gate Stage 0 by running `pdd lint --contracts && pdd status --slices --json` — fix all errors before spawning any slice worker.**

## 3. Stage 1+: build and prove slices in parallel

1. Read `pdd status --slices --json` for ready topological waves and exclusive `owns` paths.
2. Spawn one worker per ready slice heaviest-first (up to 5 concurrent workers, `depth <= 1`) with disjoint `owns` paths:
   - Each worker writes its cohesive `.prompt.md` modules, multi-state `.ui.svg` mockups (for UI screens), Stories, and JSON tests derived directly from the PRD and frozen contracts (proving every mapped `Traceability` criterion).
   - Workers run `pdd lint PATH...` on their **own paths only**, and never run repo-wide `pdd draw` or edit Stage 0 files (`product/`, `contracts/`, `pdd.json`).
3. **Incremental proving:** As each slice returns lint-clean, prove its Stories immediately with `pdd test --no-open <slice stories>` (fixing exit `1` failures with `--lf` and exit `4` refusals by name) rather than waiting to test the entire product at once.
4. **Journeys & final complete proof:** After slices land, run `pdd lint --fix` once (generating cards and fixing links), author and prove cross-part journeys in `user_stories/journeys/J1-<slug>.md` + `tests/J1-<slug>.json` (per-step `"entry_path"` + `$seed`) via `pdd test --journeys --no-open`, and finish with a **complete repo-wide `pdd test --no-open` pass** confirming **100% of `CORE` Stories and Journeys pass** with zero unresolved failures (unchanged passes reuse cache automatically). Report any genuine external/native gaps under `Not proved:`.
