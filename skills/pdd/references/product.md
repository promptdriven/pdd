# Multi-part product roadmaps and contracts

Use this reference in `product` mode when planning or coordinating a multi-part application across independent modules and shared contracts.

## 1. Sizing and workflow

- Size by architecture boundaries, not fixed Story counts:
  - **Single cohesive part:** write `product/map.md` only and deliver via normal `feature` mode.
  - **Multiple decoupled parts:** define boundaries and planned runs in `product/plan.md`, write topic contracts in `contracts/`, and keep `product/architecture.md` alongside the map and plan.
  - **Broad cross-part rollouts:** define vertical slices where Slice 1 is one thin end-to-end journey through the parts.
- Parts share **contracts**, not internal code. Feature tests fake sibling parts strictly through those contracts. Contract changes go through a plan PR.
- Inspect and advance planned runs with `pdd product status`, `pdd product next`, and `pdd product start <run>`.
- **Parallel authoring (Contract-Lock → Fan-Out):** Once `contracts/` and `product/plan.md` are locked (Wave 0), author independent runs in the same Wave in parallel when subagents are available (each part owns its own folder and shares only frozen contracts). Inside a heavy multi-file run, split Prompts, `.ui.svg` mockups, and Stories + Scenario JSON across parallel workers so the scenario worker runs `pdd lint --local` while prompts and mockups finish.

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

- State whether each part faces a person or runs headless (only user-facing parts get screens, `## Screens` rows, and `.ui.svg` mockups following [ui-and-screens.md](ui-and-screens.md); backend servers, APIs, CLIs, routers, and daemons stay screenless). For each existing screen view, put a clickable relative Markdown link in `Drawing`, such as `[ready](../prompts/<part>/views/ready__board.ui.svg)` (list every existing view for that screen; use `-` or a backticked planned filename in the initial plan PR before views exist, and update the column when part runs add or rename views).
- Write Stories in plain customer words (`As a <person>, I want <goal>, so that <reason>`). Never write component-actor Stories (`"I want the router to..."`) or duplicate plumbing Stories (`1` user goal = `1` Story).
- Store cross-part journey Stories under `user_stories/journeys/J1-<slug>.md` with paired `tests/J1.json` (chaining participating parts via per-step `"entry_path"` and shared `initial_world` via `$seed`), verified with `pdd test --journeys J1`.
- Leave unanswered questions blank with a clear recommendation and concrete example; never invent the person's answer.

## 3. `product/plan.md`

Start with `# <Product name>: plan` (optional `Through: prompt-pr|code` before the first `## ` heading).

| Heading | Columns |
|---|---|
| `## Boundaries` | `From`, `To`, `What crosses`, `Contract` |
| `## Runs` | `Run`, `Part`, `Slice`, `Stories`, `Needs`, `Shared surfaces` *(optional)* |
| `## Prompts` | List each part's checkable `.prompt.md` files and `kind: native-only` boundary specs, plus how parts start and wire together |

- Name cross-part boundary operations in `What crosses` using dotted `<part>/<prompt>.<op>` or `<prompt>.<op>` tokens so `pdd lint` and `pdd product status` catch unwired operations.
- Write each `## Boundaries` row in the direction the connection opens. A device behind NAT or USB forwarding (`adb reverse`) dials the server; the server cannot dial it. Put the message shapes for every cross-part socket, HTTP stream, or Server-Sent Events channel in one shared topic contract that both parts link.
- Split code generation along part and build boundaries. A single-part run writes code only inside its own part's build module. Never divide one part's generated code between two runs or two separately built modules. Journey runs with `Part: all` wire parts together through their contracts.
- Planned-run issues carry `<!-- pdd-product: run=RUN -->` on its own line (case-sensitive).
- **Completion target (`Through:`):** By default, each planned run delivers one implementation PR (`Through: code`). Set `Through: prompt-pr` (or pass `--through prompt-pr`) only when a multi-part product explicitly stages prompt-only PRs ahead of implementation PRs.
- **Whole-product integration & wiring contracts (where applicable to the product's architecture):** Do not stop at siloed per-part modules or disconnected stubs. Specify in `product/plan.md` and `kind: native-only` integration prompts:
  1. **Shared persistence:** unified storage/schema and migration ownership when parts share state (avoid disconnected per-part ad-hoc stores).
  2. **Transport & auth perimeter:** real authentication/authorization, session/revocation enforcement, CSRF/`Origin` validation, and server-side clocks for networked APIs or services.
  3. **Client-to-server wiring & Day-0 bootstrap:** real client-to-server transport and a documented startup/bootstrap command when parts communicate across processes.
  4. **Unmocked end-to-end journey recipe:** prove cross-part integration on the integrated branch with at least one unmocked cross-part journey recipe in `pdd.json` `verify.paths` (executed by `pdd prove`).

## 4. Topic contracts

Group related saved records and messages in `contracts/<topic>.md`, with 3–8 entities per file. Start with the topic title and an `Owner` line naming the plan run. Write a compact Mermaid `erDiagram` directly under `## Entity map` in a `mermaid` fence so GitHub renders it inline: show every entity in the file, every relation from `Rules` links, and key fields only (PK, FK, status) — the field tables stay the source of truth. Keep `|`, `{}`, `<>`, commas, and postfix `?` out of attribute types; put enums, nullability, and units in the quoted comment. Omit `subgraph` and hardcoded hex `classDef` styles. Keep `%%` comments outside `{ ... }` blocks. Use solid `--` for embedded structs and arrays and dashed `..` for references across records.

If strict JSON Schema is needed, put it in a companion `contracts/<topic>.schema.json`. Store each shape under `$defs` in that file and point to one with its full path, such as `{"$contract": "contracts/<topic>.schema.json#/$defs/Order"}`. One shape reuses another the same way; `$ref` and fragment-only pointers are refused. Refer to the schema file's path in backticks only. Keep JSON Schema out of `<details>` blocks and omit Markdown links to `.schema.json` files.

Put saved records under `## Records` and messages under `## Messages`. Give each entity a PascalCase `###` heading. Start a saved record with `Writer:` naming its one writer and a short description. Start a message with one sentence describing who sends or receives it. Messages are never saved. Use the same four-column field table for both.

```markdown
### Order
Writer: server. One customer's order and its status.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Same ID as its [OrderRequest](#orderrequest). |
| status | text | yes | `Ordered`, `Ready` or `Refused`. |
```

Link related entities in `Rules` using `#entity` anchors such as `#orderrequest` within the topic or a relative file-and-section link across topics. Readers of these tables accept unknown columns and empty `Rules` cells. The table is the source for each topic entity. Repos with existing `$contract` references can keep their H3 sections with one fenced JSON schema per section.

Keep `contracts/world.md` as an index. Under `## Who writes what`, use the table below with exactly one writer per key. Under `## Contract files`, list the topic files and link their records and messages by section. Put realistic starting data for runs and tests in `contracts/seed-world.json` (every top-level key matches a `Key` row in `contracts/world.md` `## Who writes what`). Stories can load it with `{"$seed": "contracts/seed-world.json", "set": {...}}`.

```markdown
| Key | What it holds | Writer | Readers | How it is written |
|---|---|---|---|---|
| orders | List of [Order](orders.md#order) | server | phone, server, barista | Add an order or update its status. |
```

Link the exact sections each prompt needs under `## Dependencies`. See the [dependency rules and 64 KiB limit](prompting.md#3-dependency-declarations-and-kind-native-only).

## 5. `kind: native-only` boundary specs

Follow [prompting.md §3](prompting.md#3-dependency-declarations-and-kind-native-only) for `kind: native-only` frontmatter, dependency inversion, boundary contracts, error mapping, and real-host verification cases.

## 6. `product/architecture.md`

People describe the product's intended architecture in concise, diagram-first Markdown (most products fit on one screen; aim for about 300 characters per bullet or paragraph). Cover these three sections:

- **System overview** starts with 2–4 plain-English sentences explaining how the parts fit together. For products with 3 or more parts, include one Mermaid `flowchart LR` showing:
  - each owned part from `product/map.md` `## Parts` as a box `[...]`, with solid arrows matching `product/plan.md` `## Boundaries` in the direction the connection opens;
  - each persistent data store the product owns as a cylinder `[("...")]` (noting its main world keys or key storage constraints);
  - each external system a part calls or receives callbacks from (auth, Git hosts, push, payments, local tools) as a rounded stadium `(["..."])` (use dashed arrows `-.->` for async push or external callbacks).
  Label arrows in plain words (not operation names), group repeated arrows, aim for 12 nodes or fewer, and leave out individual prompt files or endpoints (followed by one-line part summaries). Quote Mermaid labels containing `( ) / : ,`, never use `end` as a node id, and omit `subgraph` styling or hardcoded hex `classDef`.
- **Journeys** uses one `### J<n> — <name>` heading per `product/map.md` journey, with a short Mermaid `sequenceDiagram` or `flowchart` and up to 3 one-line bullets tracing user actions across parts to visible results (do not copy Story lists from `product/map.md` or `product/plan.md`).
- **Design rules** states boundaries and key design decisions as crisp one-line bullets.

When creating a brand-new multi-part repo with no `README.md`, write a concise root `README.md` (~30–50 lines) in this order:
1. `# <Product>` and the one-sentence pitch.
2. UI products only, once `.ui.svg` views exist: one compact horizontal row of 2–4 hero screens using `<p>` with `<img src="..." width="180" alt="...">` (mobile) or `width="360"` (2 desktop screens) — never stack full-size images vertically; link `product/map.md#screens` for the full screen set. Non-UI products show a 5–10 line real CLI or API example from a Story instead.
3. `## What it does`: 3–5 plain-English user bullets from the CORE Stories and journeys.
4. `## How it is built`: one short table row per part (name, what it is, folder link) plus links to `product/architecture.md`, `product/map.md`, `product/plan.md`, and `contracts/world.md` (do not copy the architecture Mermaid diagram into `README.md`).
5. `## Work on it with PDD`: exact runnable commands (`pdd lint`, `pdd test`, `pdd <screen prompt> --page`, `pdd product status`).
For multi-screen UI products (2+ screen prompts), optionally keep a ~25–30 line `product/design.md` holding shared palette, type scale, spacing, radii, and icon rules so every screen looks like one app. Prompts and contracts never link `README.md`, `product/*.md`, or `product/design.md` (0 bytes added to the 64 KiB contract cap).

PDD never overwrites `product/architecture.md`. Use `pdd lint --ai product/architecture.md` for advisory semantic review.
