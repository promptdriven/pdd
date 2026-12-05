# Multi-part product roadmaps and contracts

Use this reference in `product` mode when planning or coordinating a multi-part application across independent modules and shared contracts.

## 1. Sizing and workflow

- Size by architecture boundaries, not fixed Story counts:
  - **Single cohesive part:** write `product/map.md` only and deliver via normal `feature` mode.
  - **Multiple decoupled parts:** define boundaries and planned runs in `product/plan.md`, write topic contracts in `contracts/`, and keep `product/architecture.md` alongside the map and plan.
  - **Broad cross-part rollouts:** define vertical slices where Slice 1 is one thin end-to-end journey through the parts.
- Parts share **contracts**, not internal code. Feature tests fake sibling parts strictly through those contracts. Contract changes go through a plan PR.
- Inspect and advance planned runs with `pdd product status`, `pdd product next`, and `pdd product start <run>`.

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

- State whether each part faces a person or runs headless (only user-facing parts get screens, `## Screens` rows, and `.ui.svg` mockups following [ui-and-screens.md](ui-and-screens.md); backend servers, APIs, CLIs, routers, and daemons stay screenless).
- Write Stories in plain customer words (`As a <person>, I want <goal>, so that <reason>`). Never write component-actor Stories (`"I want the router to..."`) or duplicate plumbing Stories (`1` user goal = `1` Story).
- Leave unanswered questions blank with a clear recommendation and concrete example; never invent the person's answer.

## 3. `product/plan.md`

Start with `# <Product name>: plan` (optional `Through: prompt-pr|code` before the first `## ` heading).

| Heading | Columns |
|---|---|
| `## Boundaries` | `From`, `To`, `What crosses`, `Contract` |
| `## Runs` | `Run`, `Part`, `Slice`, `Stories`, `Needs`, `Shared surfaces` *(optional)* |
| `## Prompts` | List each part's checkable `.prompt.md` files and `kind: native-only` boundary specs, plus how parts start and wire together |

- Name cross-part boundary operations in `What crosses` using dotted `<part>/<prompt>.<op>` or `<prompt>.<op>` tokens so `pdd lint` and `pdd product status` catch unwired operations.
- Planned-run issues carry `<!-- pdd-product: run=RUN -->` on its own line (case-sensitive).
- **Completion target (`Through:`):** By default, each planned run delivers one implementation PR (`Through: code`). Set `Through: prompt-pr` (or pass `--through prompt-pr`) only when a multi-part product explicitly stages prompt-only PRs ahead of implementation PRs.
- **Whole-product integration & wiring contracts (where applicable to the product's architecture):** Do not stop at siloed per-part modules or disconnected stubs. Specify in `product/plan.md` and `kind: native-only` integration prompts:
  1. **Shared persistence:** unified storage/schema and migration ownership when parts share state (avoid disconnected per-part ad-hoc stores).
  2. **Transport & auth perimeter:** real authentication/authorization, session/revocation enforcement, CSRF/`Origin` validation, and server-side clocks for networked APIs or services.
  3. **Client-to-server wiring & Day-0 bootstrap:** real client-to-server transport and a documented startup/bootstrap command when parts communicate across processes.
  4. **Unmocked end-to-end journey recipe:** prove cross-part integration on the integrated branch with at least one unmocked cross-part journey recipe in `pdd.json` `verify.paths` (executed by `pdd prove`).

## 4. Topic contracts

Group related saved records and messages in `contracts/<topic>.md`, with 3–8 entities per file. Start with the topic title and an `Owner` line naming the plan run. Put *To be drawn by PDD* under `## Entity map` until automatic drawing ships. PDD will draw and refresh the diagram from the tables below.

Put saved records under `## Records` and messages under `## Messages`. Give each entity a PascalCase `###` heading. Start a saved record with `Writer:` naming its one writer and a short description. Start a message with one sentence describing who sends or receives it. Messages are never saved. Use the same four-column field table for both.

```markdown
### Order
Writer: server. One customer's order and its status.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Same ID as its [OrderRequest](#orderrequest). |
| status | text | yes | `Ordered`, `Ready` or `Refused`. |
```

Link related records in `Rules` so PDD can draw the relationships. Use `#orderrequest` within the topic or a relative file-and-section link across topics. Readers of these tables accept unknown columns and empty `Rules` cells. The table is the source for each topic entity. Repos with existing `$contract` references can keep their H3 sections with one fenced JSON schema per section.

Keep `contracts/world.md` as an index. Under `## Who writes what`, use the table below with exactly one writer per key. Under `## Contract files`, list the topic files and link their records and messages by section. Put starting data for runs and tests in `contracts/seed-world.json`. Stories can load it with `{"$seed": "contracts/seed-world.json", "set": {...}}`.

```markdown
| Key | What it holds | Writer | Readers | How it is written |
|---|---|---|---|---|
| orders | List of [Order](orders.md#order) | server | phone, server, barista | Add an order or update its status. |
```

Link the exact sections each prompt needs under `## Dependencies`. See the [dependency rules and 64 KiB limit](prompting.md#3-dependency-declarations-and-kind-native-only).

## 5. `kind: native-only` boundary specs

Follow [prompting.md §3](prompting.md#3-dependency-declarations-and-kind-native-only) for `kind: native-only` frontmatter, dependency inversion, boundary contracts, error mapping, and real-host verification cases.

## 6. `product/architecture.md`

Until automatic drawing ships, leave *To be drawn by PDD* under the first three section headings below. PDD will draw the pictures and link tables, mark them *Drawn by PDD from …*, and refresh them when the sources change. Write the journeys and design rules now.

| Section | Source and content |
|---|---|
| The whole product | PDD uses the `plan.md` Boundaries table to show calls between parts. Group repeated arrows, such as calls from every part to a shared trust service. |
| Inside each part | PDD shows who calls the part, which records it alone writes, which parts it calls, and links to its prompts. |
| Saved data | PDD uses `contracts/world.md` to show each saved record, its topic contract section, and its writer. |
| Journeys | People trace a user action across parts through to the visible result. |
| Design rules | People describe the product's boundaries and design decisions. |

Use the whole product, each part, and saved data views as separate zoom levels for large products.
