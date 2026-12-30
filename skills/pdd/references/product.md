# Multi-part products and contracts

Use this guide when a product has **two or more separately running programs** (e.g., UI client + server, web app + CLI, or server + background worker).

- **One part** (screens, commands, or features in one app): skip this guide and write prompts, Stories, and tests directly (add `product/design.md` only for 2+ screens).
- **Two or more parts:** give each part its own folder (`prompts/<part>/`) and lock boundaries and contracts first. Keep separate runtime tiers separate — never collapse a server, daemon, or CLI into one UI prompt.

## 1. Stage 0: map, plan, contracts, and architecture

- **`product/map.md`:** `# <Product>: map`, `Sentence: "..."`, `Size: small|medium|large (N CORE Stories, M parts)`. Tables: `## Parts` (`Part | Folder | What it is`, noting UI vs headless — only UI parts get screens/SVGs), `## Screens` *(UI parts only)*, `## Stories` (`Id | Part | Story | Tag` — every requested capability gets an owner and customer-phrased Story; `CORE` for launch scope, `LATER` for deferred items), `## Journeys`, `## Questions` (blank `Answer` with `Recommendation` + `Example`), optional `## Rules to check`. Example: [map.md](../examples/multi-part/product/map.md).
- **`product/plan.md`:** `# <Product>: plan`, `## Boundaries` (`From | To | What crosses | Contract` in connection-open direction, plain words), `## Runs` (`Run | Part | Slice | Stories | Needs | Owns` — concurrent runs get disjoint `Owns` paths never claiming Stage 0 files `product/`, `contracts/`, `pdd.json`), `## Prompts` (checkable prompts, `kind: native-only` specs, startup wiring), and for requirements specs or PRDs, `## Traceability` (`Clause | Priority | Parts | Prompt | Story:Criterion | Level`) mapping **every requested requirement and concrete sub-detail** (workflows, refusals, safety/privacy limits, edge states) to both an owning prompt and a tested `Story:Criterion` (mark only explicitly deferred items `LATER`; never compress a full spec into a subset or leave required rules prose-only).
- **`contracts/`:** 3–8 entities per `contracts/<topic>.md` with `Owner:`, compact Mermaid `erDiagram` under `## Entity map` (key fields only, `--` embedded, `..` refs), `## Records` (`Writer: <part>.`), and `## Messages` (`Field | Type | Req | Rules`). Keep `contracts/world.md` (`## Who writes what`, one writer per key + `## Contract files`) and `contracts/seed-world.json`.
- **`product/architecture.md`:** Diagram-first page: `## System overview` (2–4 plain sentences + Mermaid `flowchart LR` for 3+ parts matching `## Boundaries`, `<= 12` nodes), `## Journeys`, and `## Design rules`.

Link runnable peer prompts under `## Dependencies` so calls run live; reserve `## External ports` for external systems. Run `pdd lint --contracts` before writing slice prompts.

## 2. Stage 1+: build and prove slices

1. Run `pdd status --slices --json` for topological waves and exclusive `owns` paths.
2. Run independent ready slices in parallel (one worker per ready slice, disjoint `owns` paths): each worker writes prompts, state `.ui.svg` mockups, Stories, and tests derived directly from the request and contracts (proving every mapped `Traceability` criterion), runs `pdd lint PATH...` on its own files, and never edits Stage 0 files.
3. Prove each slice's Stories on `pdd test --no-open <slice stories>` as soon as that slice returns lint-clean (rather than waiting to test the whole product at once).
4. Put cross-part journeys in `user_stories/journeys/J1-<slug>.md` + `tests/J1-<slug>.json` (per-step `entry_path` + `$seed`), proved via `pdd test --journeys --no-open`.
5. Run `pdd lint --fix` once after slices land and confirm every `CORE` Story and journey passes; report gaps under `Not proved:`.
