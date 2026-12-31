# Products: requirements, contracts, and parallel slices

Read §1–2 whenever building from a requirements document (PRD, spec, or multi-rule issue). Read the full guide when the work has two or more independent runtime parts.

Place the PDD root (`product/`, `contracts/`, `prompts/`, `user_stories/`, `tests/`, `pdd.json`) at the repository root unless an existing PDD project already lives in a subdirectory.

## 1. Requirements first and product scope

Before writing any prompt, list every rule from the requirements document under `## Requirements` in `product/map.md` (or `## Traceability` in `product/plan.md` when an existing plan uses that table — maintain one single inventory).

```markdown
## Requirements

| Id | Requirement | Source | Priority | Owner | Verified by | Level |
|---|---|---|---|---|---|---|
| R1 | A pairing code can be redeemed at most once. | §2.1 | must | [pairing](../prompts/server/pairing.prompt.md) | `pairing#code-single-use` | Simulated |
| R2 | The relay stores zero message plaintext on disk. | §4.2 | must | [relay](../prompts/server/relay.prompt.md) | `relay#no-plaintext`, `verify:relay-storage` | Simulated + Native |
| R3 | Export monthly summary as PDF. | §6.3 | could | — | `LATER` (deferred in §6.3) | Deferred |
```

- **Atomic rows:** one row per independently testable behavior (one actor, one observable behavior, one condition or limit). Split clauses joined by "and" or commas; do not bundle unrelated requirements into one row. Keep source IDs and section citations, copying limits, codes, and visible strings verbatim.
- **Executable linkage:** every `must`, `should`, and `CORE` row links an owning `.prompt.md` AND an executable `story#criterion` check (plus `verify:<check-id>` from `pdd.json` for native mechanisms). Give native-only boundary rules a deterministic decision twin in a checkable prompt ([Native-only adapters](ports-and-native.md#native-only-adapters)). Mark `LATER` or list under `## Out of scope` only with a documented reason — zero empty stubs and zero prose-only rules.
- **Keep scope, capability, and verdict distinct:** priority (`must`/`should`/`could`/`LATER`), required proof level (`Simulated`, `Live-local`, `Native`), and actual verdict (`passed`, `failed`, `Not proved`) are separate. A required native rule stays required even when the host lacks that device; report it under `Not proved:`.
- **Size by architecture:** one part from a requirements document writes `product/map.md` (`## Requirements`, `## Stories`), then works as one part. Two or more parts write Stage 0 (`product/{map,plan,architecture}.md`, `contracts/`, `product/design.md` for 2+ screens, and `pdd.json` when real services apply), then run parallel slices.
- **Real depth per runtime part:** give every independent runtime tier named in the spec (client, API/server, CLI, worker/daemon, pipeline, device firmware) its own prompts and Stories. Split prompts into cohesive ~3–10 KB modules along domain, state, trust-boundary, or screen lines rather than monoliths or stubs. Avoid hub/coordinator prompts that grow past ~10 KB or fan out across most other prompts (creating >6-prompt Story closures): split routing/auth from domain execution, group cohesive storage ports (e.g., load/save rather than one port per record type), and use a Story `pdd-boundary` block ([Story harnesses](story-harnesses.md)) when an orchestrator Story only needs a narrow subset. Parts share contracts, not internal code.

## 2. `product/map.md`

Start with `# <Product name>: map` and `Source: <requirements path>` (or `Sentence: "<the request>"`).

| Heading | Columns |
|---|---|
| `## Parts` | `Part`, `Folder`, `What it is` (user-facing vs headless) |
| `## Screens` *(user-facing parts only)* | `Screen`, `Part`, `Purpose`, `States`, `Drawing` |
| `## Requirements` | `Id`, `Requirement`, `Source`, `Priority`, `Owner`, `Verified by`, `Level` |
| `## Stories` | `Id`, `Part`, `Story`, `Tag` (`CORE` or `LATER`) |
| `## Journeys` | `Id`, `Journey`, `Stories` |
| `## Questions` | `Id`, `Question`, `Recommendation`, `Example`, `Answer` |
| `## Out of scope` | `Id`, `Requirement`, `Source`, `Reason` |

- Only user-facing parts get `## Screens` and `.ui.svg` views ([UI and screens](ui-and-screens.md)); servers, APIs, CLIs, libraries, workers, and pipelines stay screenless. Put relative view links in `Drawing` (or `-` before views exist).
- Write Stories from a human or API-consumer goal (`1` goal = `1` Story; no component-actor Stories). A Story `Id` is its filename stem. Store cross-part journeys in `user_stories/journeys/J1-<slug>.md` with `tests/J1-<slug>.json` (per-step `"entry_path"` and shared `$seed`), proved via `pdd test --journeys`. Leave `Answer` blank on open questions with a recommendation and example.

## 3. `product/plan.md`

Start with `# <Product name>: plan` (optional `Through: prompt-pr|code` before the first `## ` heading; `Through: prompt-pr` stages prompt-only PRs ahead of Code Space, while Code Space implementation still requires approval per [SKILL.md §3](../SKILL.md#3-code-space)).

| Heading | Columns |
|---|---|
| `## Boundaries` | `From`, `To`, `What crosses`, `Contract` |
| `## Runs` | `Run`, `Part`, `Slice`, `Stories`, `Needs`, `Owns`, `Shared surfaces` *(optional)* |
| `## Prompts` | Each part's checkable prompts, `kind: native-only` adapters, and startup/wiring |

- Write each `## Boundaries` row in connection-open direction, state what crosses in plain words, and link the shared contract. When both sides have runnable prompts, link the target under `## Dependencies` so it runs live (`pdd lint` warns on `boundary-unlinked-prompts`); reserve `## External ports` for external systems.
- **Disjoint slice ownership (`Owns`):** list exclusive comma-separated repo-relative folders, files, or globs (`prompts/orders/`, `prompts/web/cart*`, `tests/J*.json`) per Stage 1+ run. Stage 1+ runs must not claim Stage 0 files (`product/`, `contracts/`, `pdd.json`, `AGENTS.md`, `CLAUDE.md`, `.gitattributes`, `.pdd/`), and concurrent runs must own disjoint paths. `pdd lint` checks the `Needs` DAG and `Owns` disjointness; `pdd status --slices --json` outputs waves, ready runs, and worker briefs.
- Split code generation along part boundaries (`Part: all` for journeys). Document persistence/migration ownership, auth/clock perimeters, real wiring, and at least one unmocked cross-part journey check in `pdd.json` `verify.checks` ([Verification §1](verification.md#1-real-user-path-and-feature-map-pddjson)).

## 4. Topic contracts

Create one focused `contracts/<domain>.md` file per distinct domain area or trust boundary (3–8 cohesive entities each) so each prompt links only the schemas it actually uses, rather than packing every entity into a single catch-all contract file alongside `contracts/world.md`. Start with `# <Topic>` and `Owner:` naming the run. Under `## Entity map`, add a compact Mermaid `erDiagram` with every entity, relation, and key fields only (`pdd lint` checks Mermaid syntax; see [Prompting §1](prompting.md#1-the-page-a-fixed-top-and-a-plain-body)).

Put saved records under `## Records` (with `Writer:` naming the single writer) and unsaved messages under `## Messages` (naming sender/receiver), each with a PascalCase `###` heading and four-column table:

```markdown
### Order
Writer: server. One customer order and its status.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Same ID as its [OrderRequest](#orderrequest). |
| status | text | yes | `Ordered`, `Ready`, or `Refused`. |
```

- **Strongly typed fields:** give every record or nested object that a part writes or a Story checks its own entity and field table, linked via `#entity` or relative cross-file anchors. Avoid untyped `object` or unshaped `array` grab-bags whose fields live only in prose.
- **`contracts/world.md` and `contracts/seed-world.json`:** `contracts/world.md` indexes every state key under `## Who writes what` (exactly one writer per key) and lists all topic sections under `## Contract files`:

```markdown
| Key | What it holds | Writer | Readers | How it is written |
|---|---|---|---|---|
| orders | List of [Order](orders.md#order) | server | client, server, worker | Add an order or update its status. |
```

- Seed realistic data in `contracts/seed-world.json` with one top-level key per `Key` row, loaded via `{"$seed": "contracts/seed-world.json", "set": {"/orders/0/status": "Ready"}}` (RFC 6901 `/` pointers). Prompts link exact sections under `## Dependencies` ([Prompting §3](prompting.md#3-dependency-declarations-and-kind-native-only), `64 KiB` cap).

## 5. `product/architecture.md` and `README.md`

Keep `product/architecture.md` diagram-first: **System overview** (2–4 sentences + one Mermaid `flowchart LR` for 3+ parts matching `## Boundaries` in connection-open direction, `<= 12` nodes, one-line part summaries), **Journeys** (one `### J<n> — <name>` per journey with a short Mermaid diagram and up to 3 bullets), and **Design rules** (one-line cross-part invariants). `pdd lint --ai product/architecture.md` runs advisory review.

For a new multi-part repo without a README, add a short root `README.md` (~30–50 lines): pitch, 2–4 hero views or a CLI/API snippet, what it does, a parts table linking `product/` and `contracts/world.md`, and PDD commands. Multi-screen apps keep `product/design.md` per [UI and screens §2](ui-and-screens.md#2-timers-and-shared-design).

## 6. Execution protocol: Stage 0, parallel slices, and finish

1. **Stage 0 (coordinator only):** author `product/{map,plan,architecture}.md` (`product/design.md` for 2+ screens), `contracts/` (topics, `world.md`, `seed-world.json`), and `pdd.json` if real services apply. Lock shared names (operations, routes, `Returns`, error codes, ports, `Tag#id`, `state.*`) and disjoint `Owns` runs. Run `pdd lint --contracts && pdd status --slices --json` and fix all errors before spawning workers. Stage 0 files are now frozen; contract amendments return to the coordinator to update, revalidate, and notify affected slices.
2. **Parallel slice workers:** spawn one worker per `ready` run from `pdd status --slices --json` (heaviest first, cap `5`, depth `<= 1`), passing its `brief` and assigned requirement rows. Workers author prompts, views, Stories, and scenarios from requirements and contracts, run scoped `pdd lint PATH...` on own paths only while drafting, and do not edit Stage 0 or paths outside `Owns`, run `pdd draw`, or spawn subagents.
3. **Coordinator proof per slice:** keep each distinct user workflow as its own concise Story rather than piling many variant JSON files under one broad Story. As each slice returns lint-clean, run `pdd lint --fix` first (syncing prompt cards and links before proof so later waves never alter proved prompt hashes or bust cache), then run `pdd test --no-open <slice Stories>` immediately instead of deferring all scenarios into one giant first batch; track batches via `pdd test --read <BATCH> --details`, route exit `1` or `4` failures back to the owning worker, iterate `--no-open --lf`, and rerun refused Stories (`4`) by name.
4. **Post-wave rollup and final green pass:** after each wave, run `pdd lint --fix` (to catch any newly added prompts before proving them), prove journeys (`pdd test --journeys --no-open`), and always finish with one complete `pdd test --no-open` pass covering 100% of `CORE` Stories and Journeys (reusing cached passes; retry once on exit `5` busy/not-run before recording `Not proved:`). Reconcile every requirement row against passing checks and list unproved or native-only gaps under `Not proved:` with reasons.
