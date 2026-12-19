# Migration plan

Plans which JavaScript or TypeScript modules of an existing codebase move into prompt space, in which batches, and which of their dependencies keep running as code. It reads repository files only, with zero AI or network calls.

Moving a large codebase into prompts all at once costs too much. Teams want to move one feature at a time, while the rest keeps running as code. The planner has to find the smallest safe slice: the selected modules, any import cycle they sit in, and the exact contracts they call. A missed import would let a generated prompt call something nobody planned for, so the planner reports every import it cannot follow instead of dropping it.

**In short**
- Starts when a host asks for a plan with `plan_prompt_batches`. There is no CLI command yet.
- Limits: reads at most `max_modules_read` modules (default 2,000). A batch holds at most `max_batch_files` files (default 8) and `max_batch_bytes` bytes (default 256 KiB). Skips `node_modules/`, `dist/`, `build/`, `coverage/`, `vendor/`, `.pdd/`, `.git/`, `fixtures/` and test files.
- When it says no: a selected module with an import it cannot resolve, a non-literal `require` or `import()`, a missing export, or a cycle over the batch limit is listed in `blocked` with an `error` diagnostic. Modules that import it are blocked too. Other batches still plan.

![Inputs, outputs and dependencies of cli/migration-plan](../../.pdd/cards/cli/migration-plan.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan_prompt_batches` | `{ files: text[], read, selections: text[], modules: map, import_map: map, active: text[], limits }` | [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan) | — | `file-owner.header_entries` |
| `format_migration_plan` | `{ plan: MigrationPlan }` | `{ json: text }` | — | — |
| `scan_module` | `{ text }` | `{ imports, exports, issues, domain_errors }` | — | — |

## Dependencies

- [File owner lookup](file-owner.prompt.md)
- [Architecture graph](arch-graph.prompt.md)
- [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan)

</details>

## Moving checkout with Mina

Mina's shop has `src/checkout.js`, which imports `quote` from `src/pricing.js` and `reserve` from `src/inventory.js`. `inventory.js` imports `query` from `src/db.js`. Mina selects `src/checkout.js`.

The plan has one batch: `src/checkout.js` alone. It calls `pricing.js#quote` and `inventory.js#reserve` as code, each with its contract digest. `db.js` is not in the plan, because only `inventory.js` calls it. `inventory.js` lists `OUT_OF_STOCK` under `domain_errors`, because it throws that error. No model is called.

## Modules and imports

**A module is one source file, unless `modules` groups files under one ID.** A selection names a module ID, a file path, or `module#operation`. A selection that names nothing gives `unknown-selection`.

The scanner removes comments first. Then it reads these forms when the module name is a string literal:

| Form | Edge kind | Required |
|---|---|---|
| `import x from 'm'`, `import 'm'` | `import` | yes |
| `import type … from 'm'` | `type` | no |
| `export … from 'm'` | `reexport` | yes |
| `require('m')` | `require` | yes |
| `import('m')` | `dynamic` | no |

A relative name resolves by trying the exact path, the TypeScript source for a `.js`, `.mjs` or `.cjs` name, each source extension, and then `index` files. `import_map` sets the target of a name directly. Bare names such as `react` or `node:fs` are outside packages, listed under `externals`. Node built-ins for files, network, processes and SQLite are also listed under `effects`.

**The planner never drops an edge it cannot follow.**

| Case | Diagnostic |
|---|---|
| No file matches | `unresolved-import` |
| Two files match, such as `util.js` and `util.ts` | `ambiguous-import`, with both in `options` |
| `require(name)` or `import(path)` with a non-literal name | `dynamic-require` or `dynamic-import` |
| The target is a test or non-source file | `unsupported-target` |

These are `error` for a required edge and `warning` for an optional one.

For example: `src/twice.js` imports `./util`, and both `src/util.js` and `src/util.ts` exist. The plan gives `ambiguous-import` with options `src/util.js` and `src/util.ts`. With `import_map` `{"./util": "src/util.ts"}`, it plans cleanly.

## Contracts

Each module's `exports` lists every exported name with its kind (`function`, `class`, `value`, `type`, `reexport`), its parameter list, and its TypeScript return type when written. The `contract_digest` covers only these. The `implementation_digest` covers the bytes of every file.

**An edit inside a function body changes the implementation digest but not the contract digest, so batches that call it keep the same `key`.** An edit to a parameter list or an export name changes both.

When a selected module imports a name that its code dependency does not export, the plan gives `missing-contract` and blocks the module.

## Cycles and batches

**A selection grows only to the import cycle it sits in.** The planner finds strongly connected components over required edges. Every module in the selected module's cycle joins the same batch. Modules outside the cycle stay as code, or as prompts if they already have a `// Prompt:` header or are listed in `active`. Their route is `code` or `prompt` in the batch's `contract_refs`.

**A `code` route pins every file it runs.** Its `pins` list each file reached by required imports, with `sha256`, stopping at a module that is already a prompt. Its `effects` list the outside resources reached anywhere in those files. A host checks the pins before it runs the code. For example: checkout's `src/inventory.js` route pins `src/db.js` and `src/inventory.js`. Replacing `src/db.js` changes those pins but not the batch `key`, and plans no batch for `src/db.js`.

Batches come in dependency order. A batch lists the batches it imports as `prerequisites`.

**A cycle over the batch limit is never split.** It gives `component-over-budget`, and `options` lists each import inside the cycle as a place to add a contract boundary.

For example: `src/orders/place.js` and `src/orders/notify.js` import each other. Selecting `place.js#place` plans one batch with both files and `cycle: true`. With `max_batch_files: 1`, the batch is blocked, and `options` lists `src/orders/notify.js -> src/orders/place.js` and `src/orders/place.js -> src/orders/notify.js`.

## Plan identity

**The same files, selections and options give byte-identical JSON, in any file order.** All lists are sorted. `plan_id` is the sha256 of the plan's JSON without `plan_id`. Files the selection never reaches do not change the plan.

`format_migration_plan` writes 2-space JSON with a trailing newline. Optional fields that are empty are left out.

The planner says no when:

- the selection names no module → `unknown-selection`
- the selection reaches more than `max_modules_read` modules → `read-limit`, and every selected module is blocked
- a required import cannot be followed → `unresolved-import`, `ambiguous-import`, `dynamic-require`, `dynamic-import`, `unsupported-target`
- a called name is not exported → `missing-contract`
- a cycle is over the batch limit → `component-over-budget`
- a selected module waits on a blocked one → `blocked-prerequisite`
- a module lists a file that does not exist → `unknown-module-file`
- a file is not UTF-8 text → `unreadable-file`

A selected module that already has a prompt is skipped with the `already-prompt` warning.
