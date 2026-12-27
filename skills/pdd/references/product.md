# Multi-part product roadmaps and contracts

Use this reference in `product` mode when planning or coordinating a multi-part application across independent modules and shared contracts.

## 1. Sizing and workflow

- Size by architecture boundaries, not fixed Story counts:
  - **Single cohesive part:** write `product/map.md` only and deliver via normal `feature` mode.
  - **Multiple decoupled parts:** define boundaries and planned runs in `product/plan.md`, write topic contracts in `contracts/`, and keep `product/architecture.md` alongside the map and plan.
  - **Broad cross-part rollouts:** define vertical slices where Slice 1 is one thin end-to-end journey through the parts.
- Parts share **contracts**, not internal code. Feature tests fake sibling parts strictly through those contracts. Contract changes go through a plan PR.
- **Full PRD coverage (no toy subsets):** When authoring from a PRD, map every numbered requirement, capability area, user loop, actor workflow, and screen in the PRD to owning `.prompt.md` files and Stories in `product/map.md` (`CORE` for launch scope; `LATER` only for explicitly deferred PRD sections) before declaring Prompt Space complete — never compress a full PRD into a small sample subset.
- **Cohesive module granularity (`~3–10 KB` per prompt):** Split multi-part products into single-responsibility `.prompt.md` modules along clear domain, state, or screen boundaries rather than collapsing many capabilities into a handful of oversized `15–20+ KB` monoliths.
- **Wave-1-first & incremental proving on large PRDs (`> 10` Stories):** Author Slice 1 in Wave 1 alongside independent peers (never serialize Slice 1 ahead of Wave 1). Run `pdd lint --contracts` before spawning; prove each slice on `pdd test --no-open` as soon as it returns lint-clean rather than waiting for all slices or authoring dozens of Stories blind. Never exit while background `pdd test` runs are unresolved (except after a two-strike service outage).

## 2. `product/map.md`

Start with `# <Product name>: map`, `Sentence: "<the person's sentence>"`, and `Size: small|medium|large (N CORE Stories, M parts)`.

| Heading | Columns |
|---|---|
| `## Parts` | `Part`, `Folder`, `What it is` |
| `## Screens` *(optional, user-facing parts)* | `Screen`, `Part`, `Purpose`, `States`, `Drawing` |
| `## Stories` | `Id`, `Part`, `Story`, `Tag` (`CORE` or `LATER`) |
| `## Journeys` | `Id`, `Journey`, `Stories` |
| `## Questions` | `Id`, `Question`, `Recommendation`, `Example`, `Answer` |
| `## Rules to check` *(optional)* | `Id`, `Owner`, `Rule`, `Verified By` |

- State whether each part faces a person or runs headless (only user-facing parts get screens, `## Screens` rows, and `.ui.svg` mockups following [ui-and-screens.md](ui-and-screens.md); backend servers, APIs, CLIs, and daemons stay screenless). Put clickable relative Markdown links for each existing view in `Drawing` (such as `[ready](../prompts/<part>/views/ready__board.ui.svg)`, or `-` / planned filename before views exist).
- Write Stories in plain customer words (`As a <person>, I want <goal>, so that <reason>`). Never write component-actor Stories (`"I want the router to..."`) or duplicate plumbing Stories (`1` user goal = `1` Story).
- Store cross-part journey Stories under `user_stories/journeys/J1-<slug>.md` with paired same-stem `tests/J1-<slug>.json` (chaining participating parts via per-step `"entry_path"` and shared `initial_world` via `$seed`), verified with `pdd test --journeys J1-<slug>`.
- Leave unanswered questions blank with a clear recommendation and concrete example; never invent the person's answer.

## 3. `product/plan.md`

Start with `# <Product name>: plan` (optional `Through: prompt-pr|code` before the first `## ` heading).

| Heading | Columns |
|---|---|
| `## Boundaries` | `From`, `To`, `What crosses`, `Contract` |
| `## Runs` | `Run`, `Part`, `Slice`, `Stories`, `Needs`, `Owns` *(optional)*, `Shared surfaces` *(optional)* |
| `## Prompts` | List each part's checkable `.prompt.md` files and `kind: native-only` boundary specs, plus how parts start and wire together |

- Describe what crosses each boundary in plain words (such as orders, status updates, or auth tokens) and link the shared topic contract in `Contract` so `pdd lint` checks cross-part boundaries and contract symmetry.
- When both sides have runnable prompts, link the real target prompt from the caller under `## Dependencies` so it runs live. Reserve `## External ports` for systems outside the repository. Lint warns with `boundary-unlinked-prompts` when a built boundary has no dependency link.
- Write each `## Boundaries` row in the direction the connection opens (clients behind NAT dial the server; the server cannot dial them). Put message shapes for every cross-part socket, HTTP stream, or SSE channel in one shared topic contract that both parts link.
- Split code generation along part and build boundaries. A single-part run writes code only inside its own part's build module. Journey runs with `Part: all` wire parts together through their contracts.
- **Disjoint slice ownership (`Owns`):** For parallel Stage 1+ authoring, add the optional `Owns` column in `## Runs` listing comma-separated repo-relative folder prefixes (`prompts/orders/`), file paths, or simple globs (`prompts/web/cart*`, `tests/J*.json`) owned exclusively by each run. Stage 1+ runs must never claim frozen Stage 0 paths (`product/`, `contracts/`, `pdd.json`, `AGENTS.md`, `CLAUDE.md`, `.gitattributes`, `.pdd/`), and concurrent (unordered) runs must have disjoint `Owns` patterns. Offline `pdd lint` validates the `Needs` DAG and `Owns` disjointness automatically, while `pdd status --slices --json` outputs the exact topological waves, exclusive `owns` paths, per-slice checks, and post-wave rollup commands (existing plans omitting `Owns` remain 100% backward compatible).
- Planned-run issues carry `<!-- pdd-product: run=RUN -->` on its own line (case-sensitive).
- **Completion target (`Through:`):** Default is one implementation PR (`Through: code`). Set `Through: prompt-pr` in `product/plan.md` when staging prompt-only PRs ahead of implementation PRs.
- **Whole-product integration:** Specify shared persistence/migration ownership, real auth/CSRF/clock perimeters, real client-to-server wiring and startup commands in `product/plan.md` and `kind: native-only` specs (following [prompting.md §3](prompting.md#3-dependency-declarations-and-kind-native-only)), plus at least one unmocked cross-part journey recipe in `pdd.json` `verify.checks` (`{"verify": {"test": "...", "checks": [{"id": "...", "name": "...", "when": ["..."], "run": "...", "needs": []}]}}`; see [verification.md](verification.md) §1).

## 4. Topic contracts

Group related saved records and messages in `contracts/<topic>.md`, with 3–8 entities per file. Start with the topic title and an `Owner` line naming the plan run. Write a compact Mermaid `erDiagram` directly under `## Entity map` in a `mermaid` fence so GitHub renders it inline: show every entity in the file, every relation from `Rules` links, and key fields only (PK, FK, status) — the field tables stay the source of truth. Keep `|`, `{}`, `<>`, commas, and postfix `?` out of attribute types; put enums, nullability, and units in the quoted comment. Omit `subgraph` and hardcoded hex `classDef` styles. Keep `%%` comments outside `{ ... }` blocks. Use solid `--` for embedded structs and arrays and dashed `..` for references across records.

Put saved records under `## Records` and messages under `## Messages`. Give each entity a PascalCase `###` heading. Start a saved record with `Writer:` naming its one writer and a short description. Start a message with one sentence describing who sends or receives it. Messages are never saved. Use the same four-column field table for both:

```markdown
### Order
Writer: server. One customer's order and its status.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Same ID as its [OrderRequest](#orderrequest). |
| status | text | yes | `Ordered`, `Ready` or `Refused`. |
```

Link related entities in `Rules` using `#entity` anchors such as `#orderrequest` within the topic or a relative file-and-section link across topics. Readers of these tables accept unknown columns and empty `Rules` cells. The table is the one source for each topic entity.

Keep `contracts/world.md` as an index. Under `## Who writes what`, use the table below with exactly one writer per key. Under `## Contract files`, list the topic files and link their records and messages by section. Put realistic starting data for runs and tests in `contracts/seed-world.json` (every top-level key matches a `Key` row in `contracts/world.md` `## Who writes what`). Stories can load it with `{"$seed": "contracts/seed-world.json", "set": {...}}`.

```markdown
| Key | What it holds | Writer | Readers | How it is written |
|---|---|---|---|---|
| orders | List of [Order](orders.md#order) | server | phone, server, barista | Add an order or update its status. |
```

Link the exact sections each prompt needs under `## Dependencies`. See the [dependency rules and 64 KiB limit](prompting.md#3-dependency-declarations-and-kind-native-only).

## 5. `product/architecture.md` and `README.md`

Describe the product's architecture in concise, diagram-first Markdown (most products fit on one screen; aim for ~300 characters per bullet or paragraph) with three sections:

- **System overview:** 2–4 plain-English sentences explaining how the parts fit together. For products with 3+ parts, include one Mermaid `flowchart LR` showing each owned part (`[...]`), solid arrows matching `product/plan.md` `## Boundaries` in connection-open direction, persistent data stores (`[("...")]`), and external systems (`(["..."])`, dashed arrows `-.->` for async push/callbacks). Label arrows in plain words, keep `<= 12` nodes, leave out individual prompt files or endpoints, quote labels containing `( ) / : ,`, never use `end` as a node id, and omit `subgraph` or hardcoded hex `classDef`. Follow with one-line part summaries.
- **Journeys:** one `### J<n> — <name>` heading per `product/map.md` journey, with a short Mermaid `sequenceDiagram` or `flowchart` and up to 3 one-line bullets tracing user actions across parts to visible results (do not copy Story lists).
- **Design rules:** crisp one-line bullets stating boundaries and cross-part invariants (prompts own the detailed rules; `product/architecture.md` holds the one-line summary).

For a brand-new multi-part repo with no `README.md`, write a concise root `README.md` (~30–50 lines): `# <Product>` + one-sentence pitch; one horizontal row of 2–4 hero `.ui.svg` screens via `<p><img src="..." width="180" alt="..."></p>` (or `width="360"` for 2 desktop screens, or a 5–10 line CLI/API example for non-UI products); `## What it does` (3–5 user bullets); `## How it is built` (parts table + links to `product/architecture.md`, `product/map.md`, `product/plan.md`, `contracts/world.md` — never copy diagrams here); and `## Work on it with PDD` (exact runnable commands). Multi-screen UI products (2+ screens) keep a short `product/design.md` (see [ui-and-screens.md](ui-and-screens.md)); UI screen prompts that reference `.ui.svg` mockups under `## Appearance` link `product/design.md` under `## Dependencies` so it stays in the runtime upload closure, while non-UI prompts and contracts never link `README.md` or `product/*.md`.

PDD never overwrites `product/architecture.md`. Use `pdd lint --ai product/architecture.md` for advisory semantic review.

## Whole-product PRD execution (Stage 0 -> Parallel Slices)

When asked to build an entire product from a PRD:

1. **Map 100% across every real runtime part:** Separate each independent runtime tier the PRD requires (for example client/UI, server/relay, local CLI/daemon/worker) in `product/map.md`. Never collapse a stateful server or local daemon into a single shallow stub prompt. List every PRD capability, screen state, safety/failure rule, `CORE` Story, and cross-part Journey; finish 100% of `product/map.md`, not just Slice 1.
2. **Stage 0 (1 turn — lock, freeze, and gate):** Author `product/{map,plan,architecture,design}.md`, shared `contracts/*`, optional shared shell/adapters, and `pdd.json`. Lock routes, operations, `Returns` keys, uniform refusal/error shapes, storage ports (`world.read`/`world.write` or `kv.get`/`kv.put` for mutable world state), `Tag#id` visibility, `state.*` keys, one ownership table (`Port/Record/State | Kind | Owner`), and `product/plan.md ## Runs` (`Needs: —` for independent parts once `contracts/` is locked; only depend on slices whose files you consume, e.g. Journeys; split large parts with `>= 5` Stories or `>= 3` prompts into balanced disjoint `Owns` slices up to 5 parallel workers). Run `pdd lint --contracts && pdd status --slices --json` — spawn nothing until clean.
3. **Stage 1+ (flat `depth <= 1` waves, `<= 5` workers, prove per slice):** As soon as `pdd lint --contracts` is clean and `pdd status --slices --json` reports `mode: "slices"` (`>= 2` ready slices), ALWAYS spawn one flat `depth <= 1` worker per `ready` slice heaviest-first (passing each `brief` verbatim) — never author a multi-slice product serially in one thread. Workers draft prompts + `.ui.svg` views, run `pdd lint --diff`, then write Stories + tests from the PRD/contract (never copying prompt guesses); workers never spawn subagents (`depth <= 1`), run `pdd draw`, or edit Stage 0 / outside `owns`. As each slice lands while peers finish, run `pdd test --no-open <slice Stories>`; route exit `1` back to slice workers in parallel (`<= 5` workers) and retry `pdd test --no-open --lf <slice Stories>` until green (per-slice max 3 identical fails; capture each slice batch ID to recover via `pdd test --read <BATCH> --details`, stop after 2 service fails—exit `5`, server `4`, unresolved `3`—under `Not proved:`).
4. **Post-wave zero-conflict rollup & whole-product proof:** Merge completed wave edits cleanly (disjoint `owns` avoids conflicts), then run `rollup_commands` from `pdd status --slices --json` (`pdd lint --fix` and `pdd draw --check`; when every slice already passed `pdd test` and no Stage 0/contract file changed, run `pdd test --affected --no-open` plus `pdd test --journeys --no-open` once Journey waves land instead of re-running all green slice scenarios from scratch; run full `pdd test --no-open` if Stage 0/contracts changed, iterating on exit `1` via `--lf <slice Stories>` under Step 3 stop guards). Report any unproved requirement honestly under `Not proved:`.

### Requirement traceability & scope triage (`product/plan.md`)

When authoring from a requirements spec, add a `## Traceability` table (`Clause | Priority | Parts | Prompt | Story:Criterion | Level`) mapping every requirement and concrete sub-detail (fields, windows, warnings, refusal copy) to an owning prompt, named Story criterion, and proof level (`Simulated` or `Deferred-native` — stay strictly in Prompt Space with zero implementation code until explicit user approval). Derive expected test values from the requirements spec and locked contract — never copy guesses from a finished prompt. For every `should` requirement, author its deterministic behavior and tests in the owning slice by default (defer only live external edges, or mark genuinely out-of-scope items `LATER` in `product/map.md` with zero empty stubs).
