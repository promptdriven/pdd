# Prompting guide

Each owned module has one `.prompt.md`. It says **what the module promises and why**. It never says how: helpers, data structures and algorithms stay free.

A prompt has two readers. A person must understand the module in 30 seconds. `pdd test` must find every rule, word for word. So the top of the page has a fixed order for the tools, and the body is plain writing for the person.

## 1. The page: a fixed top and a plain body

````markdown
# Order placement

Takes coffee orders at the counter and keeps them for the kitchen.

The kitchen cooks from this list. A bad order or a repeated order must never reach it.

**In short**
- Starts when a barista sends an order, or when the kitchen says that one is ready.
- Limits: 1 to 10 items in one order.
- When it says no: the barista gets one code, and nothing is saved.

![Inputs, outputs and dependencies of server/orders](orders.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `place_order` | [OrderRequest](../../contracts/orders.md#orderrequest) | `{ ok, order?, error? }` | `empty_customer`, `invalid_items`, `duplicate_order` | `orders_store.get`, `orders_store.put` |
| `mark_ready` | `{ id: text }` | `{ ok, order?, error? }` | `not_found`, `already_ready` | `orders_store.get`, `orders_store.put` |

## Shared state

- `orders` — `r/w` — [Order](../../contracts/orders.md#order) records

## External ports

- `orders_store.get`
- `orders_store.put`

## Dependencies

- [Order](../../contracts/orders.md#order)
- [OrderRequest](../../contracts/orders.md#orderrequest)

</details>

## From the counter to the kitchen

At 08:05 Mia takes order `ord-1` for Sam with two items: `latte` and `scone`. Order `ord-1` is saved as `Ordered`. At 08:09 the kitchen marks `ord-1` ready, and its status becomes `Ready`. **An order moves from `Ordered` to `Ready` once and never goes back.**

When an operation says no, it saves nothing. It answers `ok: false` with one code in `error`.

### `place_order`

**A barista sends a new order with a customer name and 1 to 10 items, and it is saved as `Ordered`.**

```mermaid
flowchart TD
  A["A barista sends an order"] --> B{"Customer name given?"}
  B -- No --> N1["Refuse a blank name"]
  B -- Yes --> C{"Item count allowed?"}
  C -- No --> N2["Refuse the item count"]
  C -- Yes --> D{"Order identifier in use?"}
  D -- Yes --> N3["Refuse a repeated order"]
  D -- No --> E["Save the order"]
```

It says no in the first of these cases that is true:

1. the name is blank after trimming → `empty_customer`
2. there are no items, or more than 10 → `invalid_items`
3. the `id` is already used → `duplicate_order`

The limit of 10 keeps the kitchen queue short. Mia sends `ord-2` with 11 items and gets `invalid_items`.

### `mark_ready`

**The kitchen marks a saved order as `Ready` for pickup.**

It says no when:

- no order has this `id` → `not_found`
- the order is already `Ready` → `already_ready`
````

### The top is fixed. Five rules keep the tools correct.

1. **Top order.** `# Title`. One plain sentence that says what the module does. Then the reason, as one or two plain sentences with no label in front. Then `**In short**` with three short bullets (what starts the module, its key limits with numbers, what a person notices when the main thing fails). The card image (`pdd draw` generates `<stem>.prompt.svg`; never edit it by hand). Then ONE `<details>` block with `<summary>Inputs, outputs &amp; dependencies</summary>`. A small helper with nothing for a table has no card and no block.
   - The first sentence needs no other page. If a part's name does not explain itself, say what it is ("the relay is the server between the phone and the computers"). Do not open with `Own <file>`.
   - The reason names the harm that the rules prevent. Never write "Why:" in front of it.
2. **The block holds names, shapes and links. It holds no rule.** A sentence with "never", "must" or "only when" is a rule, and it goes in the body.
   - One table with `Takes` and `Returns` columns, plus `Errors` (codes a caller can get) and `Calls` (ports and peer operations used). Link contract records right in the cell.
   - Table heading: `## Interface` (checkable module), `## Commands` (CLI), `## Controls` (screen), or `## Routes` / `## Port bindings` (`native-only` adapter). First column: `Operation`, `Command`, `Control`, `Route`, `Port`, `Trigger`, or `Function` (names in backticks; visible label for a control).
   - After the table: `## Screen state` (screens), `## Shared state` (`reads` or `r/w` + record), `## External ports`, `## Port bindings` (adapters providing ports, as bullets or a `Port` table), and `## Dependencies` last. Omit empty sections. Keep one blank line after `</summary>` and one before `</details>`.
3. **The body starts with a `##` heading of your choice.** Never use `## Domain decisions` or start a body heading with a plumbing word (also with `Public` in front): Operations, Interface, API, Commands, Functions, Methods, Handlers, Ports, External ports, Port bindings, Resources, Tools, Calls, Dependencies, Appearance.
4. **One operation section has the heading `` ### `op_name` ``.** Use the exact table name (lowercase letters, digits and `_`) and nothing else on the line. Every operation of a module that `pdd test` can run gets one. Put them in any order under any `##` chapters.
5. **Be exact where a test looks.** Every code, number, unit and visible text a Story checks is in backticks, word for word. Every `Errors` code has its case in the body. Distinguish missing, `null`, empty, `0` and `false`; trimmed vs raw; before a limit vs at it. This rule wins over "say it once": a value a Story checks stays in the body even when a contract has it.

**By kind:** UI screens place a visible `## Appearance` (Fidelity line and `.ui.svg` views) between `**In short**` and the card ([ui-and-screens.md](ui-and-screens.md)). CLIs put `` Entry: `main({ argv, stdin? })` `` under `## Commands`, above the table. `kind: native-only` adapters start with frontmatter (`kind` and `reason` only; see §3).

**Updating an existing prompt:** Rewrite the whole page cleanly into one fixed top, one `<details>` block, and a plain body so every rule lives in its one right home.

### Each fact has one home. Say it once.

- **`contracts/<topic>.md` owns what a record is:** each field's meaning, type, allowed values, starting value and format. Name and link the record once in the body; do not re-list its fields there.
- **The block owns the wiring:** names, `Takes`/`Returns` shapes, error lists, calls, HTML ids, screen-state first values, state keys, port names and links.
- **The body owns the decisions:** who may act, limits, check order, each refusal case, what changes afterwards, exact user-visible text and why. A person never needs to open the block or a contract to follow the body, so repeat headline numbers in plain words ("the code works for 10 minutes").

### The body is free. Write it for a person who is new to the project.

Everything below `</details>` is yours: headings, order, paragraphs, lists and tables. Match the module's real shape. Split a module when a chapter has its own state and its own reason. Write what a person needs to approve the module, and stop. Leave out engineer notes, internal steps and bookkeeping words unless a test checks them.

- **Open every body with one short real run.** Follow one named person through the good path in 4 to 8 short sentences with real values. Later sections keep the rules, refusals and examples without retelling the good path.
- **Say who acts and what they get.** Open each operation with one sentence a person could say out loud: who asks and what works. Good path first, refusals after.
- **Use short sentences and common words.** One idea per sentence, active voice. Split sentences that need brackets, semicolons or a third comma. Write "save" (not "persist"), "doing it twice changes nothing" (not "idempotent"), "it says no" (not "is refused with"). Explain special words on first use or drop them.
- **Say the value, not the field.** Write "its summary reads `Disconnected by owner`", not "sets `status_summary`". Name a field only when two could be confused.
- **One line for each refusal:** plain case, an arrow, the `code`. State shared refusal behavior once at the top. When check order matters or a refusal writes state, use one top-to-bottom table and say so.
- **Give the reason for a surprising rule** in one short sentence next to it.
- **Give one real example where a rule has numbers or an order.** One sentence with real values directly after the rule (one example per operation or screen state is enough).
- **Bold one takeaway sentence per section.** Exactly one whole-sentence rule per section; remove other bold text from running prose so scanning bold lines teaches the core rules.
- **Use one word for one meaning.** Keep terms consistent across the page and draw a crisp one-sentence line whenever two rules seem to clash.
- **Say the fact, not the plan label.** Replace internal labels ("Slice 1", "Premise P1", "bound ports") with the plain fact they mean.
- **Say what, never how.** No load-and-save steps, pseudocode, `===`, `&&`, helper names or port signatures. `native-only` adapters are the one exception: keep wire formats, SQL and locking, and say in one plain sentence what each is for.

### When to draw a Mermaid diagram

- **Keep at most one Mermaid diagram per prompt — choose a state diagram OR a flowchart, not both.**
  - **3 or more states → `stateDiagram-v2`:** Start the section naming the states with one small `stateDiagram-v2` showing every transition (label each arrow with its operation and condition). Do **not** add extra flowcharts for individual transitions when the state diagram already covers them. *(Add a second state diagram only if the prompt owns two separate state records.)*
  - **Fallback / multi-tier routing or 4+ ordered checks (non-UI, no state diagram) → one 4–10-box `flowchart TD`:** Put it right after the bold takeaway sentence, before the refusal list or table. Group simple field checks in one box (`"Request valid?"`).
- **Keep exact error codes, numbers and field names in text or tables.** State names are fine. On GitHub, use short IDs (`A`, `B`, `N1`), avoid `end`, double-quote labels with punctuation and omit colors, styles and `classDef`.
- **Skip Mermaid for UI screens and simple helpers.** UI screens use `.ui.svg` mockups. Skip Mermaid on small helpers or short CRUD prompts with fewer than 3 states and fewer than 4 ordered checks (even if a helper has 2 input refusals).

### Four tests before you finish

1. **The 30-second test.** Read only headings, bold sentences, diagrams, and the first sentence of each section. If you still miss what the module does or never does, move the good path up and cut paragraphs a person would not miss.
2. **The stranger test.** Does a new teammate grasp every sentence on first read without the block or code? Cut sentences that only fill fields or speak only to engineers.
3. **The test-writer test.** Can someone write every Story expected value from this page and its linked contract sections alone? Replace vague lines ("handles bad input") with the exact case and answer.
4. **The twin test.** Cut sentences that repeat the block, a contract or the line before. If every section has the same skeleton, merge small ones and give space to the hard one.

The stranger test strips machine detail; the test-writer test stops you from cutting too much. A prompt must pass both.

## 2. 100% Truth Rule, top-of-file headers, and Hybrid Brownfield PRs

- **100% Truth Rule.** A `.prompt.md` owns **100%** of its code file — never write half-prompts and never force whole-repo rewrites. Either adopt a small clean module (at most **3** external ports and no direct ORM/SDK singletons), extract a pure decision core into a new PDD file, or make a plain code fix with a failing-first test. Non-behavioral logs, metrics and traces do not need port mocks unless observability output is part of the user contract.
- **Top-of-file ownership headers.** Put the ownership header in the first 4 KiB of every owned code file, after any required preamble (shebang, directive, build tag or license), followed by one blank line:
  - JS/TS/Go/Rust/C/Java: `// Prompt: prompts/<name>.prompt.md`
  - Python/Shell/Ruby/YAML: `# Prompt: prompts/<name>.prompt.md`
  - HTML/Markdown/XML: `<!-- Prompt: prompts/<name>.prompt.md -->` · MDX/JSX: `{/* Prompt: prompts/<name>.prompt.md */}`
  - Commentless files (such as JSON): bind in root `pdd-bindings.json`. Only headers and `pdd-bindings.json` confer ownership.
- **Hybrid Brownfield PRs.** A brownfield PR may pair prompt-owned PDD modules (100% Truth) with small surgical edits to unowned legacy wiring, routes, ORM adapters or migrations verified natively. Never give `.prompt.md` owners to tests (`test/`, `tests/`, `*.test.*`), fixtures, CI configs, manifests or docs.

## 3. Dependency declarations and `kind: native-only`

- **64 KiB contract cap and section anchors.** List required peer prompts and shared contract sections under `## Dependencies` using relative links with `#section` anchors, such as `[Order](../../contracts/orders.md#order)`. Every Markdown link to a contract anywhere in the prompt counts toward the **64 KiB** cap (`referenced-contract-cap-exceeded`). A link without an anchor loads the entire file. Never minify JSON or schemas to fit; split by topic ([product.md §4](product.md#4-topic-contracts)).
- **Ports, CLIs and stateless models.** Inject outside effects (DB, filesystem, HTTP, clock, RNG, IDs, subprocesses) as inputs or `<port>.<op>` operations ([stories.md](stories.md)). A checkable CLI puts `` Entry: `main({ argv, stdin? })` `` under `## Commands` and returns `{ exit_code, stdout, stderr }` under `# <cmd>` (avoid `pdd`, `node`, `gh`, `git`; never exit `125`; end output lines with `\n`). Keep pure math, pricing and analytical models as stateless JSON-in → JSON-out operations.
- **Dependency direction.** Checkable prompts depend only on shared contracts or checkable peers — **never** list a `kind: native-only` adapter under `## Dependencies` of a checkable prompt. Invert the arrow so the adapter links the checkable domain prompt.
- **Adapters (`kind: native-only`).** Use YAML frontmatter (`kind: native-only` and `reason:` naming the physical effect — live sockets, fsync, OS signals, subprocess TTYs, crypto) only for physical/OS plumbing with `0` Stories. An adapter is complete enough to build from alone, yet reads like every other prompt — never use engineer headings like "Boundary and runtime contract", "Error mapping and failure behavior" or "Real-host verification cases":
  1. **Tell one real run:** under a plain heading, follow one named person (such as Sam) from start to end with real commands, times and ids. State exact wire formats, DDL/SQL, files, locking and timings at the step where they happen, then add rules the run did not show.
  2. **Give failures as one 3-column table:** `What goes wrong | What the person or caller sees | What the adapter does next`.
  3. **Give real-machine checks** as a short numbered list with no fakes: what we run and what we must see.

## 4. Behavioral preservation and numerical meaning

- **Behavioral refinement vs drop-in replacement.** Behavioral refinement preserves named behavior and public interfaces while stating allowed variation (default when working from source alone). Drop-in replacement also preserves invocation forms, representation, identity and side-effect order.
- **Preserve exact semantics.** Keep domains, units, defaults, ties, duplicates, ordering, mutability and serialization intact, and flag genuine evidence gaps instead of inventing narrower rules. Store money in integer minor units, state rounding rules explicitly, and preserve publication time, source identity, units and nonfinite/overflow behavior.

## 5. Expected values, approvals, and merges

- **Expected values** come from the Story and the person — never from observed code or Prompt Interpreter output, and never silently changed to force a pass.
- **Approvals.** Follow [SKILL.md](../SKILL.md) Step 3: share changed prompts and Stories with real check and live run results in chat or GitHub PR review, and wait for approval before Code Space (a question, change request or earlier message is not approval). Never invent a person's decision.
- **Merges.** `pdd` has no merge command. Merge only on an explicit human request after required checks are green.
