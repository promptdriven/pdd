# Build a whole product

When an application spans multiple decoupled parts — such as a client screen, an API server, and a worker — use `/pdd` in `product` mode to plan the map, boundaries, shared topic contracts, and cross-part journeys before writing module prompts or code.

## Choose the right shape

Size by architecture boundaries rather than fixed Story counts:

| Shape | Product files | How work runs |
|---|---|---|
| **Single cohesive part** | `product/map.md` | Deliver through normal `/pdd` `feature` mode. |
| **Multiple decoupled parts** | `product/map.md`, `product/plan.md`, `product/architecture.md`, `contracts/` | Build one part at a time against shared contracts; verify cross-part journeys with `pdd test --journeys`. |
| **Broad cross-part rollout** | Same as multi-part, plus vertical slices | Slice 1 delivers one thin end-to-end journey across every participating part. |

Parts share **contracts**, not internal code. Single-part tests fake sibling parts strictly through those contracts, and contract changes go through a dedicated plan PR.

## Files in a multi-part PDD repository

The [product reference](../skills/pdd/references/product.md) defines every table and rule.

| Path | What it holds |
|---|---|
| `product/architecture.md` | Diagram-first overview you own (PDD never overwrites it): a concise `## System overview` with a `<= 12`-node Mermaid `flowchart LR` (for 3+ parts), `## Journeys`, and one-line `## Design rules`. |
| `product/map.md` | Parts (noting whether each faces a person or runs headless), optional `## Screens` (with clickable relative links to `.ui.svg` views), `## Stories` (`CORE` / `LATER`), `## Journeys`, `## Questions`, and optional `## Rules to check`. |
| `product/plan.md` | `## Boundaries` (written in connection-open direction with dotted `<part>/<prompt>.<op>` tokens), `## Runs`, `## Prompts` (checkable `.prompt.md` files and `kind: native-only` boundary specs), and optional `Through: prompt-pr\|code`. |
| `contracts/world.md` | Index of shared state (`## Who writes what`, with exactly one writer per key) and `## Contract files` linking each topic's records and messages by section. |
| `contracts/<topic>.md` | 3–8 related entities per topic: compact Mermaid `erDiagram` under `## Entity map`, saved records (`Writer:`) under `## Records`, and unsaved messages under `## Messages` using four-column tables (`Field \| Type \| Req \| Rules`). |
| `contracts/seed-world.json` | Realistic starting data for runs and tests (every top-level key matches a `Key` row in `contracts/world.md`). |
| `prompts/<part>/*.prompt.md` | Plain-English module prompts with cards rendered into `.pdd/cards/` by `pdd draw` and exact contract `#section` links under `## Dependencies`. |
| `product/design.md` | Short (~25–30 line) shared visual token sheet for any UI product (1+ styled screen), linked under `## Dependencies` of every UI screen prompt so the Prompt Interpreter reads it. |
| `prompts/<part>/views/*.ui.svg` | Realistic SVG mockups next to each user-facing screen prompt. |
| `user_stories/journeys/J1-<slug>.md` | Cross-part journey Story paired with `tests/J1.json`. |

## Write topic contracts cleanly

Each `contracts/<topic>.md` keeps the field table as the single source of truth and renders its relationships visually inline on GitHub:

````markdown
# Orders contract

Owner: server-1.

## Entity map

```mermaid
erDiagram
  OrderRequest ||..|| Order : "creates"
  Order {
    text id PK
    text status "Ordered, Ready or Refused"
  }
```

## Records

### Order
Writer: server. One customer's order and its status.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Same ID as its [OrderRequest](#orderrequest). |
| status | text | yes | `Ordered`, `Ready` or `Refused`. |

## Messages

### OrderRequest
Sent by the phone app to the server. Never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Chosen by the phone app. |
````

Link related entities inside `Rules` using `#entity` anchors within the same topic or relative `#entity` links across topics. In `contracts/world.md`, name the single writer for each world key:

```markdown
| Key | What it holds | Writer | Readers | How it is written |
|---|---|---|---|---|
| orders | List of [Order](orders.md#order) | server | phone, server, barista | Add an order or update its status. |
```

Stories and journeys load shared starting data from `contracts/seed-world.json` with `{"$seed": "contracts/seed-world.json", "set": {...}}`.

## Keep prompts under the 64 KiB contract cap

Under `## Dependencies` inside each prompt's `<details>` spine, link only the exact contract sections the prompt needs — for example `[Order](../../contracts/orders.md#order)` — plus `[Design](../../product/design.md)` on UI screen prompts when `product/design.md` exists. A link without a `#section` anchor loads the entire file, even when other links select specific sections. Every linked Markdown file counts toward the **64 KiB per-prompt cap** (`referenced-contract-cap-exceeded`), so keep `product/design.md` concise (~25–30 lines). Non-UI prompts and contracts never link `README.md` or `product/*.md`, and UI prompts never link `README.md` or other `product/*.md` files.

## Plan, build, and verify slices

1. **Approve the map and plan PR:** Review `product/map.md`, answer every blank row in `## Questions`, and approve `product/plan.md`, `product/architecture.md`, and `contracts/`. Run offline `pdd lint` and optional advisory `pdd lint --ai product/architecture.md`.
2. **Deliver each part slice:** Work one planned run at a time (each planned-run GitHub issue carries `<!-- pdd-product: run=RUN -->` on its own line). Author the part's prompts, `.ui.svg` mockups (for user-facing parts), Stories, and tests; render cards with `pdd draw`; prove in Prompt Space with `pdd lint`, `pdd test`, and `pdd run`; then implement Code Space after approval (`Through: code` by default, or `Through: prompt-pr` to stage prompt-only PRs first).
3. **Verify cross-part journeys in Prompt Space and Code Space:**
   - Author cross-part journey Stories under `user_stories/journeys/J1-<slug>.md` with paired `tests/J1.json` chaining participating parts via per-step `"entry_path"` and shared `$seed` state.
   - Verify journeys on the Prompt Interpreter:

     ```sh
     pdd test --journeys
     pdd test --journeys J1
     ```

   - Wire real persistence, auth/CSRF/clock perimeters, and startup commands through `kind: native-only` boundary specs, add at least one unmocked cross-part journey recipe to `pdd.json` `verify.checks`, and verify the real built system with:

     ```sh
     pdd prove --base origin/main
     ```

## See also

- [Product roadmaps and contracts reference](../skills/pdd/references/product.md) — Full authoring specification for agents.
- [Prompting guide](PROMPTING.md) — Human-first prompt format, `.prompt.svg` cards, and `kind: native-only` boundary specs.
- [Workflows in depth](workflows.md) — Interactive `/pdd` modes and Autopilot.
- [PDD's own architecture](../product/architecture.md) — A live example of `product/architecture.md`, [`product/map.md`](../product/map.md), [`product/plan.md`](../product/plan.md), and [`contracts/world.md`](../contracts/world.md).
