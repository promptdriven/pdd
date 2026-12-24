# Migration plan

Plans which JavaScript or TypeScript modules of an existing codebase move into prompt space, in which batches, and which of their dependencies keep running as code. It reads repository files only, with zero AI or network calls.

Moving a large codebase into prompts all at once costs too much. Teams want to move one feature at a time, while the rest keeps running as code. The planner has to find the smallest safe slice: the selected modules, any import cycle they sit in, and the exact contracts they call. A missed import would let a generated prompt call something nobody planned for, so the planner reports every import it cannot follow instead of dropping it.

**In short**
- Starts when a host asks for a plan with `plan_prompt_batches`. There is no CLI command yet.
- Limits: reads at most `max_modules_read` modules (default 2,000). A batch holds at most `max_batch_files` files (default 8) and `max_batch_bytes` bytes (default 256 KiB). Skips `node_modules/`, `dist/`, `build/`, `coverage/`, `vendor/`, `.pdd/`, `.git/`, `fixtures/` and test files.
- When it says no: a selected module with an import it cannot resolve, a non-literal `require`, a missing export, TypeScript that Node cannot run (an `enum`, a decorator, JSX), a code dependency that cannot run, or a cycle over the batch limit is listed in `blocked` with an `error` diagnostic. Modules that import it are blocked too. Other batches still plan.

![Inputs, outputs and dependencies of cli/migration-plan](../../.pdd/cards/cli/migration-plan.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `plan_prompt_batches` | `{ files: text[], read, selections: text[], modules: map, import_map: map, active: text[], limits }` | [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan) | — | `file-owner.header_entries` |
| `format_migration_plan` | `{ plan: MigrationPlan }` | `{ json: text }` | — | — |
| `scan_module` | `{ text }` | `{ imports, exports, issues, domain_errors, unloadable, erased }` | — | — |

## Dependencies

- [File owner lookup](file-owner.prompt.md)
- [Architecture graph](arch-graph.prompt.md)
- [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan)

</details>

## Moving checkout with Mina

Mina's shop has `src/checkout.js`, which imports `quote` from `src/pricing.js` and `reserve` from `src/inventory.js`. `inventory.js` imports `query` from `src/db.js`. Mina selects `src/checkout.js`.

The plan has one batch: `src/checkout.js` alone. It calls `pricing.js#quote` and `inventory.js#reserve` as code, each with its contract digest. `db.js` has no record in `modules`, because only `inventory.js` calls it. Its import from `inventory.js` is still in `edges`, because `inventory.js` runs as code. `inventory.js` lists `OUT_OF_STOCK` under `domain_errors`, because it throws that error. No model is called.

## Modules and imports

**A module is one source file, unless `modules` groups files under one ID.** A selection names a module ID, a file path, or `module#operation`. A selection that names nothing gives `unknown-selection`. A `module#operation` whose operation the module does not export gives `unknown-operation` and plans nothing for it, so a typo never widens the plan to the whole file.

**A file belongs to at most one module.** A file listed under two IDs gives `conflicting-module-file` on both, and both are blocked. A listed file must be a source file outside the skipped folders, or it gives `unsupported-module-file`. A listed file that does not exist gives `unknown-module-file`. Each of these blocks the module that lists it.

The scanner splits the text into tokens, so comments, strings, template literals and regular expressions are never read as imports. Spacing does not matter: `import{b}from'./b.js'` is an import, and `"See require('./x')"` is a string. It reads these forms when the module name is one string literal:

| Form | Edge kind | Required |
|---|---|---|
| `import x from 'm'`, `import 'm'` | `import` | yes |
| `import type … from 'm'` | `type` | no |
| `export … from 'm'` | `reexport` | yes |
| `require('m')` | `require` | yes |
| `import('m')` | `dynamic` | no |

A relative name resolves by trying the exact path, the TypeScript source for a `.js`, `.mjs` or `.cjs` name, each source extension, and then `index` files. `import_map` sets the target of a name directly. An entry for a relative name, such as `./util`, picks among the files that name can mean in the importing folder, or stands in when there is none, because `./util` means another file in each folder. Bare names such as `react` or `node:fs` are outside packages, listed under `externals`. Node built-ins for files, network, processes and SQLite are also listed under `effects`.

**Path aliases come from the nearest `tsconfig.json`.** The planner reads `compilerOptions.paths` and `compilerOptions.baseUrl`, following `extends` to other files in the repository. Comments and trailing commas are allowed. A `paths` pattern with the longest text before its `*` wins, and each of its targets is tried in order, like a relative name. A pattern that matches but names no file gives `unresolved-import`, because the config says the name is local. A name under `baseUrl` that matches no file is an outside package. A name that cannot be a package, such as `@/lib/x` or `~/x`, with no matching pattern, gives an `unresolved-alias` warning and is listed under `externals`. A config that cannot be read gives an `unreadable-tsconfig` warning.

- A pattern of only `*` matches every name, so a miss there is an outside package. Names that start with `node:` skip aliases.
- `${configDir}` is the folder of the nearest config, not of the file it extends.
- A folder without a `tsconfig.json` may have a `jsconfig.json`, read the same way.
- A `tsconfig.json` with `references`, as Vite writes it, that does not include the file hands it to the first referenced config that does, by `files`, `include` and `exclude`.

**A package of the same repository is local code.** Its folder is listed in `workspaces` of a `package.json` or in `pnpm-workspace.yaml`. Its name resolves as in Node: `exports`, then `main`, then `index`. An entry that is not in the repository, such as a `dist/` file nobody built, gives `unresolved-import`.

For example: `packages/pricing/package.json` is named `@acme/pricing` and exports `./src/index.ts`. `src/checkout.ts` imports `@acme/pricing`. The plan calls `packages/pricing/src/index.ts` as code.

For example: `tsconfig.json` extends `tsconfig.base.json`, which maps `@/*` to `src/*`. `src/checkout.ts` imports `@/lib/pricing`. The plan calls `src/lib/pricing.ts` as code, and both config files are build inputs.

**The planner never drops an edge it cannot follow.**

| Case | Diagnostic |
|---|---|
| No file matches | `unresolved-import` |
| Two files match, such as `util.js` and `util.ts`, or `pricing.ts` and `pricing/index.ts` under `baseUrl` | `ambiguous-import`, with both in `options` |
| A workspace package has no such entry, or names a file that is not there | `unresolved-import` |
| `require(…)` or `import(…)` whose argument is not one string literal, such as `require(name)` or `import('./plugins/' + name)` | `dynamic-require` or `dynamic-import` |
| The target is a test or non-source file | `unsupported-target` |
| A `tsconfig.json` `paths` pattern matches but names no file | `unresolved-import` |
| A name looks like a path alias (`@/`, `~`) and no pattern matches | `unresolved-alias` (always a warning) |

These are `error` for a required edge and `warning` for an optional one.

For example: `src/twice.js` imports `./util`, and both `src/util.js` and `src/util.ts` exist. The plan gives `ambiguous-import` with options `src/util.js` and `src/util.ts`. With `import_map` `{"./util": "src/util.ts"}`, it plans cleanly.

## Contracts

Each module's `exports` lists every exported name with its kind (`function`, `class`, `value`, `type`, `reexport`), its parameter list, and its TypeScript return type when written. The parameter list ends at its matching `)`, so a callback type such as `cb: (msg: string) => void` keeps every parameter after it, and a change to a later parameter changes the contract. Brackets, angle brackets and strings are matched the same way: `Promise<{ total: number }>` is one return type. A name that is declared first and exported later takes the kind and parameters of its declaration: `export { quote }`, `export default quote` and `module.exports = { quote }` all show `quote(lines)`. A class lists its constructor as `constructor(…)`. An overloaded function lists its first signature, and the others in `overloads`; the one with the body is left out, because callers cannot see it. The `contract_digest` is the full interface: these exports, the module's `domain_errors` and its `effects`. So renaming an error or importing `fs` changes it, and a body-only edit does not. The `implementation_digest` covers the bytes of every file.

**An edit inside a function body changes the implementation digest but not the contract digest, so batches that call it keep the same `key`.** An edit to a parameter list, a return type or an export name changes both. A batch's `key` also covers the contract digest of each prerequisite module it calls. So when checkout and pricing are both selected, changing `quote(lines)` to `quote(lines, tax)` changes checkout's key, but a body-only edit to `quote` does not.

**An imported name must come from the file the import names.** It counts if that file exports it, itself or through `export * from`. The default import of a CommonJS file is its whole `module.exports`, so it always counts, and so does any name of a `module.exports` that spreads another object. Otherwise the plan gives `missing-contract` and blocks the importer. This holds for every dependency: code, prompt, another selected module, or a module in the same cycle. In a module of several files, another file's export does not count. It is checked at any depth: a code module that imports a missing name cannot load, so it cannot run, and the selected modules that need it get `broken-dependency`. Prompt modules are not checked, because their code does not run.

For example: `src/db.js` renames `query` to `renamedQuery`, and `src/inventory.js` still imports `query`. Selecting checkout and report gives `missing-contract` on `inventory.js` and blocks checkout with `broken-dependency`. Report still runs.

**TypeScript that Node cannot run is blocked.** Node runs TypeScript by stripping types, so code that needs a compiler cannot load: an `enum` or `const enum`, a `namespace` that holds values, a constructor parameter property such as `constructor(private db: Db)`, a decorator, a cast written `<string>value`, `import db = require(…)`, `export =`, and JSX in `.tsx` or `.jsx` files. A file with one gives `node-cannot-load`, an error on its module. A selected module with it is blocked, and so is each selected module that needs it through code. `declare` forms and `import type` are erased, so they are fine: a module that only imports an enum's type still runs.

**A type used as a value cannot load either.** Node removes the interface but keeps `import { Line } from './types'`, and then finds no `Line`. That import, `export { Line } from './types'`, and `export { Line }` of a local interface give `node-cannot-load`, unless they say `type Line`.

**A code dependency that cannot run blocks the modules that need it.** A code module has an error of its own, such as an import that matches no file, a missing export or an `enum`, or it needs such a module through other code. Then each selected module that needs it gets `broken-dependency`, and the first error is listed too. Selecting the broken module too does not change that. The walk stops at prompt dependencies, which are called by contract. For example: `src/db.js` imports `./driver.js`, which does not exist. Selecting checkout and report blocks checkout, which needs `inventory.js` → `db.js`. Report runs, because it only needs pricing.

## Cycles and batches

**A selection grows only to the import cycle it sits in.** The planner finds strongly connected components over required edges. Every module in the selected module's cycle joins the same batch. Modules outside the cycle stay as code, or as prompts if they are listed in `active`. Their route is `code` or `prompt` in the batch's `contract_refs`. When a header names a prompt file that does not exist, the module is not owned and stays code, with a `missing-owner-prompt` warning.

**A header names an owner; only activation makes a prompt route.** A module is owned when it is in `active` or its `// Prompt:` header names a prompt file that exists. It is a `prompt` route, with role `prompt`, only when it is in `active`: the caller lists the prompts whose current activation was validated. An owned module that is not active keeps running as code, with route `code`.

**A selected module that is already owned is skipped, with its cycle.** It gives `already-prompt`, and none of its cycle peers are planned. When a selected module's cycle holds an owned member, the cycle has no clear boundary: the code members are blocked with `mixed-cycle` until a contract boundary is added inside it.

**A `code` route pins every file it runs.** Its `pins` list each file reached by required imports, with `sha256`, stopping at a module that is already a prompt. Its `effects` list the outside resources reached anywhere in those files. A host checks the pins before it runs the code. For example: checkout's `src/inventory.js` route pins `src/db.js` and `src/inventory.js`. Replacing `src/db.js` changes those pins but not the batch `key`, and plans no batch for `src/db.js`.

Batches come in dependency order. A batch lists the batches it imports as `prerequisites`.

**`edges` lists the imports of all code that runs.** That is the selected modules and every code module they reach through required imports, stopping at prompts. Each edge has `target`, the file its name resolved to. A host loads that file for the import, so names without an extension and path aliases resolve the same way as in the plan. `build_inputs` lists the nearest `package.json` and `tsconfig.json` (with the files it extends) of each of these files. For example: selecting checkout lists `inventory.js` → `db.js`, though `db.js` has no record in `modules`.

**A cycle over the batch limit is never split.** It gives `component-over-budget`, and `options` lists each import inside the cycle as a place to add a contract boundary.

For example: `src/orders/place.js` and `src/orders/notify.js` import each other. Selecting `place.js#place` plans one batch with both files and `cycle: true`. With `max_batch_files: 1`, the batch is blocked, and `options` lists `src/orders/notify.js -> src/orders/place.js` and `src/orders/place.js -> src/orders/notify.js`.

## Plan identity

**The same files, selections and options give byte-identical JSON, in any file order.** All lists are sorted. `plan_id` is `plan:` plus the sha256 of the plan's JSON with the `plan_id` field left out (not set to empty). Files the selection never reaches do not change the plan.

`format_migration_plan` writes 2-space JSON with a trailing newline. Optional fields that are empty are left out.

The planner says no when:

- the selection names no module → `unknown-selection`
- the selection names an operation the module does not export → `unknown-operation`
- the selection reaches more than `max_modules_read` modules → `read-limit`, and every selected module is blocked
- a required import cannot be followed → `unresolved-import`, `ambiguous-import`, `dynamic-require`, `unsupported-target`
- a called name is not exported by the file it is imported from, at any depth of code → `missing-contract`
- a file uses TypeScript Node cannot strip (`enum`, a `namespace` with values, a parameter property, a decorator, `<type>value`, `import x =`, `export =`), JSX, or a type as a value → `node-cannot-load`
- a code module it needs cannot run → `broken-dependency`
- its cycle is partly in prompt space → `mixed-cycle`
- a cycle is over the batch limit → `component-over-budget`
- a selected module waits on a blocked one → `blocked-prerequisite`
- a module lists a file that does not exist → `unknown-module-file`
- a module lists a file another module lists → `conflicting-module-file`
- a module lists a test, fixture or non-source file → `unsupported-module-file`
- a file is not UTF-8 text → `unreadable-file`

Warnings do not block: `already-prompt` for a selected module that is already owned by a prompt, `missing-owner-prompt` for a header that names a missing prompt, `unresolved-alias` for a name that looks like an alias with no matching pattern, `unreadable-tsconfig` for a config that cannot be read, and `dynamic-import` or an optional edge that cannot be followed.
