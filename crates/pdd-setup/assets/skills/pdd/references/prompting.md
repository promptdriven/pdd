# Prompting guide

Each owned production module has one canonical `.prompt.md` stating **what the module does and why** in plain English for humans first. Leave private helpers, internal data structures, and algorithms free within the required observable behavior.

## 1. Human-first prompt craft

**Never say HOW:** Write plain English for a human reader first. Keep zero pseudocode (`===`, `!==`, `&&`, `||`, `\n`-escaped templates, step-by-step `if`/`else` recipes), zero storage-driver signatures (`store.load({ key: text }) -> { value: any }`), and zero field-by-field `null`/`0` constructor recipes (put initial record defaults in `contracts/<topic>.md` entity tables).

Follow these six authoring habits (natural information order, **not** a rigid heading syntax):

1. **Why first:** Right under `# Title`, write 2–3 plain sentences stating what this module owns and *why* its key rules exist.
2. **Inputs & outputs above the fold:** For multi-operation modules, open with a compact `## Operations at a glance` Markdown table (`Operation | Takes | Returns | What it does`) — this table is an advisory, forgiving authoring habit (never a hard lint gate) and replaces redundant `Input:`/`Output:` lines below each operation. Link shared contract types (`[OrderRequest](../../contracts/orders.md#orderrequest)`) instead of re-typing their fields; write inline typed shapes (`{ ok: boolean, error?: text }`) **only** when no linked contract type exists — **never both**.
3. **Tables first; optional-only Mermaid:** Mermaid stays in `product/architecture.md` and `contracts/<topic>.md`. Inside `*.prompt.md`, write **no Mermaid by default** — use a compact Markdown table for 4 or more branches or guards. Add an optional tiny `stateDiagram-v2` **only** for genuine multi-state lifecycles (never for Inputs/Outputs, and never on UI screens, CLIs, 1-operation modules, simple CRUD, or `kind: native-only` specs). Diagrams illustrate the prose — never put a rule only in a diagram.
4. **Observable outcomes & exact contract:** Name exact operation names, non-contract field names, units, error codes, and user-visible strings in backticks. Distinguish missing vs `null` vs empty vs `0` vs `false`, early refusal vs surviving state, and comparison values vs stored values. State shared state and cross-operation guards once.
5. **One rule, one owner:** Keep one business rule in one canonical prompt and link it. Keep prompts cohesive (`40–120` lines typical, `<= 350` lines max; keep declarative wire/data fences `<= 15` lines in checkable prompts; never minify JSON/schemas or hide fixed typed catalogs inside opaque `"payload_json"` strings).
6. **Outcomes, not imperative steps:** Write `"A returning customer keeps their account id"`, not `"look up by id; if found, update..."`.

### Worked example (human-first, runtime-compatible)

```markdown
# Coffee order placement

Manages customer coffee orders from submission through kitchen pickup.

**Why these rules exist:** Kitchen capacity is finite and order IDs come from client retries, so every order must bound its item count, reject duplicate IDs without mutating existing tickets, and move strictly forward from `Ordered` to `Ready`.

## Operations at a glance

| Operation | Takes | Returns | What it does |
|---|---|---|---|
| `place_order` | [OrderRequest](../../contracts/orders.md#orderrequest) | `{ ok, order?, error? }` | Validates and saves a new `Ordered` ticket. |
| `mark_ready` | `{ id: text }` | `{ ok, order?, error? }` | Marks an `Ordered` ticket as `Ready` for pickup. |
```

Optional — add a tiny `stateDiagram-v2` **only** for a genuine multi-state lifecycle (omit on UI, CLI, 1-op, CRUD, or `native-only` prompts):

```mermaid
stateDiagram-v2
  [*] --> Ordered: place_order (1-10 items, unused id)
  Ordered --> Ready: mark_ready
```

```markdown
## Shared rules

- **World state:** Reads and updates [Order](../../contracts/orders.md#order) records under world key `orders`.
- **Fail closed:** Every refusal returns `ok: false` with its code in `error` and writes nothing.

## Operations

### `place_order`

Creates a new coffee order when the customer name and item list are valid and the order ID is unused.

- A blank customer name (after trimming) is refused with `empty_customer`.
- An empty `items` list or more than 10 items is refused with `invalid_items`.
- An `id` that already exists is refused with `duplicate_order`, leaving existing orders unchanged.
- Valid orders are saved with status `"Ordered"` and returned with `ok: true` and the saved `order`.

Calls: `orders_store.get`, `orders_store.put`

### `mark_ready`

Marks an existing `Ordered` ticket as `"Ready"` for pickup.

- Unknown `id` is refused with `not_found`.
- An order that is already `"Ready"` is refused with `already_ready`.
- Otherwise updates status to `"Ready"` and returns `ok: true` with the updated `order`.

Calls: `orders_store.get`, `orders_store.put`

## External ports

- `orders_store.get`
- `orders_store.put`

## Dependencies

- [Order](../../contracts/orders.md#order)
- [OrderRequest](../../contracts/orders.md#orderrequest)
```

### What the runtime reads today

Keep these six parser hooks intact so `pdd lint` and the interpreter execute prompts cleanly today (all other headings and prose stay freeform):

| Hook | Current rule |
|---|---|
| `## Operations` | Keep an `## Operations` (or `## Public operations`) heading with one `` ### `op_name` `` heading per operation (never replace operation headings with a table alone). |
| `Calls:` | End each operation that calls a peer prompt or port with `Calls: <module>.<op>` on its own line (strict `<module>.<op>` tokens only, no trailing prose). |
| `## External ports` | List called port operations as names-only bullets at the bottom (e.g., `- \`orders_store.get\``) — no driver type signatures needed. |
| `## Dependencies` | Place relative Markdown links to peer prompts and `#section`-anchored shared contracts at the bottom (within the 64 KiB contract cap). |
| `## Appearance` | On UI screen prompts, place `.ui.svg` image links and the Fidelity line under `## Appearance` ([ui-and-screens.md](ui-and-screens.md)). |
| Ownership line | Optional `Own ...` opening hint works alongside the opening Why; real code ownership comes from `// Prompt:` headers (§2). |

## 2. 100% Truth Rule, top-of-file headers, and Hybrid Brownfield PRs

- **100% Truth Rule:** A `.prompt.md` owns **100%** of its code file — never write half-prompts and never force whole-repo rewrites. Either adopt one small clean module, extract a pure decision core into a new PDD file (*Functional Core, Imperative Shell*), or make a plain code fix with a failing-first regression test.
- **3-Port Adoption Rule & ambient telemetry:** Adopt an existing legacy module in place only when it has **`<= 3` external ports** and no direct ORM/SDK singletons; otherwise extract the pure decision core and keep outer wiring as a thin adapter. Non-behavioral `logger`, `metrics`, and `tracing` calls do not need port mocking unless observability output is part of the user contract.
- **Top-of-file header standard:** Place the explicit ownership header inside the first 4 KiB of every owned code file, after any required file preamble (shebang, directive, build tag, or license line), **followed by a blank line**:
  - JS/TS/Go/Rust/C/Java: `// Prompt: prompts/<name>.prompt.md`
  - Python/Shell/Ruby/YAML: `# Prompt: prompts/<name>.prompt.md`
  - HTML/Markdown/XML: `<!-- Prompt: prompts/<name>.prompt.md -->`
  - MDX/JSX: `{/* Prompt: prompts/<name>.prompt.md */}`
  - Commentless files (e.g. JSON): bind in root `pdd-bindings.json`.
  - Only explicit headers and `pdd-bindings.json` confer ownership; prose mentions and filename matches are advisory hints only.
- **Hybrid Brownfield PR lane:** Brownfield PRs may combine newly extracted or prompt-owned PDD modules (strict 100% Truth) with small surgical edits to unowned legacy wiring, routes, ORM adapters, or migrations verified natively.
- **Never own non-product files:** Test suites (`test/`, `tests/`, `*.test.*`), fixtures, CI configs, manifests, and docs never get `.prompt.md` owners.

## 3. Dependency declarations and `kind: native-only`

- List required peer prompts under `## Dependencies` using relative Markdown links. Link each required shared contract section by its heading anchor, for example `[Order](../../contracts/orders.md#order)` for `### Order`. Every Markdown link to a contract file anywhere in the prompt counts toward the 64 KiB cap; use section anchors in those links too.
- Keep loaded contract text within **64 KiB per prompt**; oversized prompts are refused before execution (`referenced-contract-cap-exceeded`). A link without an anchor loads the whole file, even when other links to that file name exact sections. See the [topic contract layout](product.md#4-topic-contracts).
- Inject outside effects (DB, filesystem, HTTP, clock, RNG, IDs, child processes) via explicit inputs or `<port>.<op>` operations (simulation bindings live in [stories.md](stories.md)).
- **CLI programs & pure stateless models:** A CLI program exposes `main({ argv, stdin? }) -> { exit_code, stdout, stderr }` under `# <cmd>` (avoiding `pdd`, `node`, `gh`, `git`; never exit `125`; end output lines with `\n`). Author pure math, pricing, capacity, analytical, or simulation models as stateless JSON-in → JSON-out operations with parameters and seeded RNG passed as explicit inputs rather than unnecessary CLI or file wrappers.
- **Dependency direction:** Checkable domain, CLI, and screen prompts depend only on shared contracts or checkable peers — **never** list a `kind: native-only` adapter under `## Dependencies` of a checkable prompt. Invert the dependency so the `kind: native-only` adapter depends on the checkable domain prompt.
- Use YAML frontmatter **only** for pure physical/OS plumbing with `0` Stories:

```yaml
---
kind: native-only
reason: <concrete physical effect bound ports cannot fake, e.g. fsync, live sockets, OS signals, subprocess TTYs, crypto>
---
```

- Every `kind: native-only` prompt is a complete executable boundary specification (never a thin stub). Include `## Dependencies` linking the checkable domain prompt(s) it wires and three parts:
  1. **Boundary & runtime contract:** concrete DDL/SQL/HTTP/wire schemas (declarative `sql`/`ddl`/`openapi`/`yaml`/`json`/`protobuf`/`graphql` fences allowed; no imperative code), locking/concurrency rules, CLI/OS boundaries, and exact `<port>.<op>` bindings matching linked checkable prompts.
  2. **Error mapping & failure behavior:** how driver, transport, permission, sandbox, timeout, and malformed-input failures map fail-closed to observable exit codes, HTTP statuses, or domain errors.
  3. **Real-host verification cases:** concrete non-mocked probes exercising real binaries, drivers, local servers, sockets, auth, and filesystem/OS boundaries.

## 4. Behavioral preservation and numerical meaning

- **Behavioral refinement** preserves named behavior and public interfaces while stating permitted variation. **Drop-in replacement** additionally preserves invocation forms, representation, identity, and side-effect ordering. With source alone and no chosen mode, default to behavioral refinement.
- Preserve domains, units, defaults, ties, duplicates, ordering, mutability, and serialization. Flag genuine evidence gaps instead of inventing narrower rules.
- For financial or metrics modules, represent money in integer minor units, state rounding rules explicitly, and preserve publication time, source identity, units, and nonfinite/overflow behavior.

## 5. Expected values, approvals, and merges

- **Expected values** come from the Story and the person — never from observed code or interpreter output, and never edited silently to force a pass.
- **Approvals:** Follow the Prompt-Space gate in [SKILL.md](../SKILL.md) Step 3, share the prompt/Story changes with real check and Simulator results in chat or GitHub PR review, and wait for the person's approval before Code Space (a question, change request, or earlier message is not approval; no exact phrase is needed). Never invent a person's decision.
- **Merges:** `pdd` has no merge command. Never auto-merge without explicit permission — merge only on an explicit human request after required checks are green.
