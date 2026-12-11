# Prompting guide

Each owned production module has one canonical `.prompt.md` stating **what the module must do and why**: ownership, domain decisions, public operations, and consequential failure edges.

State domain rules clearly while leaving private helpers, internal data structures, and algorithms free within the required observable behavior.

## 1. Contract content and ownership

A module prompt covers three parts (small modules may combine them):

| Part | Required meaning | Placement |
|---|---|---|
| Domain decisions | Purpose, inputs, outcomes, guards, precedence, technical invariants (schema bounds, normalization, security invariants) and why rules exist | `## Domain decisions` near the top |
| Public contract | Exact operation names, signatures, defaults, bindings, units, and input/output/error shapes | Beside the rule or in one named contract section |
| Consequential operations | Evaluation order, port effects, and surviving state when a guard or dependency fails | Storage once in `## External ports`; order only where a person or test can see it, with the reason |

Make every observable input and output field, unit, and error shape explicit:

- When linking a shared entity table or using an existing `$contract` schema, use it for field types and requiredness. State domain rules, invariants, ordering, and nonobvious semantics in prose.
- Use the exact public operation names and input/output field names used by the Story's tests. For fields outside a shared contract, name each field and type. List concrete properties or explicitly say `"open object"`. Split distinct write-port payloads into separate `<port>.<op>` operations or use a tagged envelope.
- Distinguish missing vs `null` vs empty vs `0` vs `false`, early refusal vs partial state mutation, and comparison values vs stored values. Never minify JSON onto one line, and never minify a schema to fit the 64 KiB cap; split the contract by topic instead. Never hide a fixed catalog of typed operations or records inside an opaque string field such as `"payload_json": {"type": "string"}`.
- Keep one business rule in one owning prompt; link the canonical owner instead of duplicating prose.
- Write domain rules in plain English (what and why, not how). Keep typed shapes (such as `{ saved: boolean }`), field tables, and exact user-visible strings, commands, error text, and exit codes in backticks — they are the public contract. Do not put code logic in prose: no `===`, `!==`, `&&`, `||`, `\n`-escaped string templates, step-by-step `if`/`else` recipes, or pasted example value dumps.
- Put one collapsed `<details><summary>Inputs, outputs &amp; dependencies</summary>` block near the top with `## Interface` (`| Operation | Takes | Returns | Errors | Calls |`), `## Shared state`, `## External ports`, and `## Dependencies` (rendered by `pdd draw` into `![...](<name>.prompt.svg)`). Describe each operation human-first below under `` ### `op_name` ``: one plain-English sentence of purpose and why, then crisp outcome bullets (not step-by-step plumbing).
- State storage and shared guards once. In `## External ports`, name each world key, say that operations read a list and save the updated list back, and say that refusals return `ok: false` with `error` and write nothing — do not repeat `load`/`save` steps inside every rule. State cross-operation guards (such as active session checks or CLI defaults) once in `## Domain decisions`; individual operations may refer to them briefly (`"Signed-in phone only."`) and reuse linked contract types instead of re-typing 8-field inline JSON walls.
- Name observable outcomes, not imperative steps (`"A returning person keeps their account id"`, not `"look up by id; if found, update..."`). For CLI or multi-outcome tables, name the first column `Case` or `Result`.
- Aim for about 300 characters per bullet or paragraph. Use a compact Markdown table or Mermaid `flowchart TD` when an operation has 4 or more branches or states. Keep prompts crisp and cohesive (`~3–6` operations, `40–120` lines typical, `<= 350` lines max); split along a domain seam when one file mixes unrelated loops.
- In checkable domain prompts, keep declarative code or wire fences short (about 15 lines max) and keep saved-record schemas in `contracts/<topic>.md` entity tables rather than pasting raw DDL into the prompt. `kind: native-only` boundary specs may include full concrete DDL, SQL, OpenAPI, or wire schemas (§3). Keep imperative implementation code out of prompts.

Example of a plain-English domain prompt (collapsed `<details>` I/O table for `pdd draw`, human-first outcomes, storage stated once):

```markdown
# Order placement

Own coffee order validation and persistence for the server.

![Inputs, outputs and dependencies of order-placement](order-placement.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `place_order` | `{ id: text, customer: text, items: text[] }` | `{ ok, order?, error? }` | `empty_customer`, `invalid_items`, `duplicate_order` | `orders_store.get`, `orders_store.put` |

## Shared state

- `orders` — `r/w` — [Order](../contracts/orders.md#order) records

## External ports

- `orders_store.get`
- `orders_store.put`

## Dependencies

- [Order](../contracts/orders.md#order)

</details>

## Domain decisions

- Orders require a non-empty customer name and 1 to 10 items so kitchen queues stay bounded.
- Duplicate order IDs are refused without changing existing orders. Any refusal returns `ok: false` with its code in `error` and writes nothing.

### `place_order`

**Creates a new coffee order for a customer when the request is valid and the order ID is unused.**

- A blank customer name (after trimming) is refused with `empty_customer`.
- An empty `items` list or more than 10 items is refused with `invalid_items`.
- An `id` that already exists is refused with `duplicate_order`, leaving existing orders unchanged.
- Valid orders are saved with status `"Ordered"` and returned with `ok: true` and the saved `order`.
```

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

- **Expected values** come from the Story and the person — never from observed code or Prompt Interpreter output, and never edited silently to force a pass.
- **Approvals:** Follow the Prompt-Space gate in [SKILL.md](../SKILL.md) Step 3, share the prompt/Story changes with real check and Prompt Interpreter run results in chat or GitHub PR review, and wait for the person's approval before Code Space (a question, change request, or earlier message is not approval; no exact phrase is needed). Never invent a person's decision.
- **Merges:** `pdd` has no merge command. Never auto-merge without explicit permission — merge only on an explicit human request after required checks are green.
