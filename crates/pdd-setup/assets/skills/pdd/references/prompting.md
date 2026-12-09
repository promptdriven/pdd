# Prompting guide

Each owned production module has one canonical `.prompt.md` stating **what the module must do and why**: ownership, domain decisions, public operations, and consequential failure edges.

State domain rules clearly while leaving private helpers, internal data structures, and algorithms free within the required observable behavior.

## 1. Contract content and ownership

A module prompt covers three parts (small modules may combine them):

| Part | Required meaning | Placement |
|---|---|---|
| Domain decisions | Purpose, inputs, outcomes, guards, precedence, technical invariants (symlinks, `.GIT` casing, schema rules, bounds) and why rules exist | `## Domain decisions` near the top |
| Public contract | Exact operation names, signatures, defaults, bindings, units, and input/output/error shapes | Beside the rule or in one named contract section |
| Consequential operations | Evaluation order, port effects, and surviving state when a guard or dependency fails | Storage once in `## External ports`; order only where a person or test can see it, with the reason |

Make every observable input and output field, unit, and error shape explicit:

- When linking a shared entity table or using an existing `$contract` schema, use it for field types and requiredness. State domain rules, invariants, ordering, and nonobvious semantics in prose.
- Use the exact public operation names and input/output field names used by the Story's tests. For fields outside a shared contract, name each field and type. List concrete properties or explicitly say `"open object"`. Split distinct write-port payloads into separate `<port>.<op>` operations or use a tagged envelope.
- Distinguish missing vs `null` vs empty vs `0` vs `false`, early refusal vs partial state mutation, and comparison values vs stored values. Never minify JSON onto one line, and never minify a schema to fit the 64 KiB cap; split the contract by topic instead. Never hide a fixed catalog of typed operations or records inside an opaque string field such as `"payload_json": {"type": "string"}`.
- Keep one business rule in one owning prompt; link the canonical owner instead of duplicating prose.
- Write domain rules in plain English (what and why, not how). Keep typed shapes (such as `{ saved: boolean }`), field tables, and exact user-visible strings, commands, error text, and exit codes in backticks — they are the public contract. Do not put code logic in prose: no `===`, `!==`, `&&`, `||`, `\n`-escaped string templates, step-by-step `if`/`else` recipes, or pasted example value dumps.
- Shape each operation human-first: open with one plain-English sentence of purpose and why, then crisp outcome bullets (not step-by-step plumbing), then the `Input:`, `Output:`, and `Calls:` lines neatly below. Keep the `## Public operations` (or `## Operations`) heading and one `` ### `op_name` `` heading per operation, with `Calls:` at the start of its own line in strict `<module>.<op>` form. Do not rename the section to `## Interface` (`Calls:` lines are checked under operations or ports headings).
- State storage and shared guards once. In `## External ports`, name each world key, say that operations read a list and save the updated list back, and say that refusals return `ok: false` with `error` and write nothing — do not repeat `load`/`save` steps inside every rule. State cross-operation guards (such as active session checks or CLI defaults) once in `## Domain decisions`; individual operations may refer to them briefly (`"Signed-in phone only."`) and reuse linked contract types instead of re-typing 8-field inline JSON walls.
- Name observable outcomes, not imperative steps (`"A returning person keeps their account id"`, not `"look up by id; if found, update..."`). For CLI or multi-outcome tables, name the first column `Case` or `Result`.
- Aim for about 300 characters per bullet or paragraph. Use a compact Markdown table or Mermaid `flowchart TD` when an operation has 4 or more branches or states. Keep prompts crisp and cohesive (`~3–6` operations, `40–120` lines typical, `<= 500` lines max); split along a domain seam when one file mixes unrelated loops. Re-read each prompt before finishing to remove stray self-corrections and oversized bullets.
- In checkable domain prompts, keep declarative code or wire fences short (about 15 lines max) and keep saved-record schemas in `contracts/<topic>.md` entity tables rather than pasting raw DDL into the prompt. `kind: native-only` boundary specs may include full concrete DDL, SQL, OpenAPI, or wire schemas (§3). Keep imperative implementation code out of prompts.

Example of a plain-English domain prompt (human-first outcomes, storage stated once, exact operation and field names preserved):

```markdown
# Order placement

Own coffee order validation and persistence for the server.

## Domain decisions

- Orders require a non-empty customer name and 1 to 10 items so kitchen queues stay bounded.
- Duplicate order IDs are refused without changing existing orders.

## External ports

Orders are stored as one list under world key `orders`. Operations read with `orders_store.get` and save updates with `orders_store.put`. Any refusal returns `ok: false` with its code in `error` and writes nothing.

- `orders_store.get({ id: text }) -> { order: Order | null }`
- `orders_store.put({ order: Order }) -> { ok: boolean }`

## Public operations

### `place_order`

Creates a new coffee order for a customer when the request is valid and the order ID is unused.

- A blank customer name (after trimming) is refused with `empty_customer`.
- An empty `items` list or more than 10 items is refused with `invalid_items`.
- An `id` that already exists is refused with `duplicate_order`, leaving existing orders unchanged.
- Valid orders are saved with status `"Ordered"` and returned with `ok: true` and the saved `order`.

Input: `{ id: text, customer: text, items: text[] }`.
Output: `{ ok: boolean, order?: Order, error?: text }`.
Calls: `orders_store.get`, `orders_store.put`
```

## 2. 100% Truth Rule, top-of-file headers, and Hybrid Brownfield PRs

- **100% Truth Rule:** A `.prompt.md` owns **100%** of its code file — never write half-prompts and never force whole-repo rewrites. Either adopt one small clean module, extract a clean pure decision core into a new PDD file (*Functional Core, Imperative Shell*), or make a plain code fix with a failing-first regression test.
- **Top-of-file (first 4 KiB) header standard:** Place the explicit ownership header inside the first 4 KiB of every owned code file, after any shebang (`#!`), `'use client'`/`'use server'`, `<?php`/`<?xml`, Python PEP 263 encoding, `//go:build`, Astro `---`, or SPDX license line — **followed by a blank line** (prevents `go doc` capture and keeps import sorters from pushing it past 4 KiB):
  - JS/TS/Go/Rust/C/Java: `// Prompt: prompts/<name>.prompt.md`
  - Python/Shell/Ruby/YAML: `# Prompt: prompts/<name>.prompt.md`
  - HTML/Markdown/XML: `<!-- Prompt: prompts/<name>.prompt.md -->`
  - MDX/JSX: `{/* Prompt: prompts/<name>.prompt.md */}`
  - Commentless files (e.g. JSON): bind in root `pdd-bindings.json`.
  - Legacy `Generated from <path>.prompt.md` headers remain readable for compatibility.
  - Only explicit headers and `pdd-bindings.json` confer ownership; opening-sentence prose mentions and filename matches are advisory hints only.
- **Hybrid Brownfield PR lane:** Brownfield PRs may combine newly extracted or prompt-owned PDD modules (strict prompt-first 100% Truth) with small surgical edits to unowned legacy wiring, routes, ORM adapters, or migrations verified natively (Red→Green TDD on bugs, native tests, `pdd lint --diff`, and `pdd prove`).
- **Never own non-product files:** Test suites (`test/`, `tests/`, `*.test.*`), fixtures, CI configs, manifests, and docs never get `.prompt.md` owners.

## 3. Dependency declarations and `kind: native-only`

- List required peer prompts under `## Dependencies` using relative Markdown links. Link each required shared contract section by its heading anchor, for example `[Order](../../contracts/orders.md#order)` for `### Order`. Add one link per needed section. Every Markdown link to a contract file anywhere in the prompt counts toward the 64 KiB cap; use section anchors in those links too.
- Keep loaded contract text within **64 KiB per prompt**; oversized prompts are refused before execution (`referenced-contract-cap-exceeded`). A link without an anchor loads the whole file, even when other links to that file name exact sections. Use section links to keep unused entities, pictures, and other text out of the prompt's contract budget. See the [topic contract layout](product.md#4-topic-contracts).
- Inject outside effects (DB, filesystem, HTTP, clock, RNG, IDs, child processes) via explicit inputs or `<port>.<op>` operations ([ports-and-cli.md](ports-and-cli.md)).
- **Pure stateless quantitative, analytical, and simulation prompts:** Author pure math, pricing, capacity, analytical, and simulation models (e.g., Monte Carlo) as pure stateless data-in → data-out operations — structured JSON input → JSON output, passing parameters, scenario data, and seeded RNG (or explicit draw inputs) directly as input fields rather than wrapping the model in unnecessary CLI `argv` or fake file wrappers. Keeping the model pure lets it stay simple and run fast directly in Prompt Space before deciding whether implementation code or an outer CLI/file wrapper is needed.
- **Dependency direction:** Checkable domain, CLI, and screen prompts depend only on shared contracts or checkable peers — **never** list a `kind: native-only` adapter under `## Dependencies` of a checkable prompt. Invert the dependency so the thin `kind: native-only` adapter depends on the checkable domain prompt.
- Use YAML frontmatter **only** for pure physical/OS plumbing with `0` Stories:

```yaml
---
kind: native-only
reason: <concrete physical effect bound ports cannot fake, e.g. fsync, live sockets, OS signals, subprocess TTYs, crypto>
---
```

- Every `kind: native-only` prompt is a complete executable boundary specification (never a thin stub). Include `## Dependencies` linking the checkable domain prompt(s) it wires (never the reverse) and three parts:
  1. **Boundary & runtime contract:** concrete DDL/SQL/HTTP/wire schemas (declarative `sql`/`ddl`/`openapi`/`yaml`/`json`/`protobuf`/`graphql` fences are allowed; keep imperative implementation code out), locking/concurrency rules, CLI/OS/TTY boundaries, and exact `<port>.<op>` bindings matching linked checkable prompts.
  2. **Error mapping & failure behavior:** how driver, transport, permission, sandbox, timeout, and malformed-input failures map fail-closed to observable exit codes, HTTP statuses, or domain errors.
  3. **Real-host verification cases:** concrete non-mocked probes exercising real binaries, drivers, local servers, OS sandboxes, `/dev/tty`, multi-turn CLI state, and payloads `> 4 KiB`.

## 4. Behavioral preservation and numerical meaning

- **Behavioral refinement** preserves named behavior and public interfaces while stating permitted variation. **Drop-in replacement** additionally preserves invocation forms, representation, identity, and side-effect ordering. With source alone and no chosen mode, default to behavioral refinement.
- Preserve domains, units, defaults, ties, duplicates, ordering, mutability, and serialization. Flag genuine evidence gaps instead of inventing narrower rules.
- For financial or metrics modules, represent money in integer minor units, state rounding rules explicitly, and preserve publication time, source identity, units, and nonfinite/overflow behavior.

## 5. Expected values, approvals, and merges

- **Expected values** come from the Story and the person — never from observed code or interpreter output, and never edited silently to force a pass.
- **Approvals:** By default for new features and behavior changes (unless the person explicitly opts out in settings or instructions), run `pdd lint`, `pdd test --jit` (with mandatory fallback to plain `pdd test` if `--jit` exits `2` or `5` — never jump to Code Space on a `--jit` failure), and a live **PDD Simulator** run (works for every project type, no UI needed: `--cli` for CLIs, `--serve [PORT]` for HTTP APIs, direct `pdd <PROMPT.md> [ARGS...]` or `--page` / `--tab call` for pure math/data prompts, and `--page` for UI screens) first, share the prompt/Story changes, check results, and real live Simulator output in chat or on a GitHub pull request, and wait for the person's approval before moving into Code Space (a question, change request, or earlier message is not approval; no exact phrase is needed). If plain `pdd test` or the Simulator fails or is unavailable, pause in Prompt Space and report the block rather than silently writing code; the person can always explicitly opt out. Never invent a person's decision.
- **Merges:** `pdd` has no merge command. Never auto-merge without explicit permission — merge only on an explicit person request, after verifying required checks are green and posting the merge request comment; use `--match-head-commit <head>`.
