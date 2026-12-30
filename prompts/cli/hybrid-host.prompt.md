---
kind: native-only
reason: Running pinned code in permission-limited child processes, module load hooks, SQLite transactions and timeouts need verification against real processes and files.
---

# Hybrid host

Lets a migrated prompt call other prompts and the code that has not moved yet, in one test. It gives each migrated operation its declared calls and resource bindings, and runs pinned JavaScript and TypeScript code offline as the local code worker.

A migrated prompt still calls code that stays behind, and that code may reach a database. If the host ran whatever is on disk, a changed file or a hidden network call could pass as evidence. If it quietly swapped a missing database for test data, a test could pass against the wrong thing. So every call must be declared, every code file must match the plan, and every resource must be one the person approved.

**In short**
- Starts when a host calls `resolveHybrid`, then `doorSetup` for the shared `pdd.door.v2` Host, with a [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan), a batch ID, approved resources and result rules. There is no CLI command yet.
- Limits: 5,000 ms and 256 KiB of messages per code call, call depth 8, 256 resource calls per code call, by default.
- When it says no: the call gets a `refused`, `unavailable` or `unknown` outcome with a named code. Nothing falls back to another route, and an unknown end after a write is never retried.

![Inputs, outputs and dependencies of cli/hybrid-host](../../.pdd/cards/cli/hybrid-host.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolveHybrid` | `{ root, plan: MigrationPlan, batch, resources, results }` | `{ schema: "pdd.hybrid-bindings.v1", ok, plan_id, batch, root_candidates, operations, routes, links, resources, build_inputs, diagnostics }` | — | `fs.read` |
| `doorSetup` | `{ root, hybrid, resources }` | `{ ok, setup, databases, routes, diagnostics }` | — | `fs.read` |
| `createCodeExecutor` | `{ root, hybrid, resources, limits? }` | `{ isolation, openScenario, check }` | — | `node.exec`, `sqlite.open` |
| `openScenario().call` | `{ path, operation, input, call_id?, depth?, signal? }` | `{ outcome, evidence }` | — | `node.exec`, `sqlite.open` |

## External ports

- `fs.read`
- `node.exec`
- `sqlite.open`

## Dependencies

- [Migration plan](migration-plan.prompt.md)
- [Migration batch](migration-batch.prompt.md)
- [Client JIT host](client-jit-host.prompt.md)
- [Code-Space JIT](code-space-jit.prompt.md)
- [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan)

</details>

## Checking out with Mina

Mina's plan migrates `src/checkout.js`. Pricing is already an active prompt, and `src/inventory.js` stays as code. Inventory reads stock through `src/db.js`, which throws "no database configured" on its own. Mina approves one resource: `inventory-db`, a simulation with adapter `src/db.js`, grants `read` and `write`, and one seed row, tea with stock 3.

`resolveHybrid` gives checkout two calls: `prompts/pricing.prompt.md#quote` as `prompt` and `src/inventory.js#reserve` as `code`, with the `inventory-db` binding. One scenario checks out 2 teas at $3. Checkout and pricing run as prompts, and inventory runs as pinned code against a fresh copy of the seed. The result is `{"total": 6}`. A second checkout of 2 teas in the same scenario gives `OUT_OF_STOCK`. A new scenario starts again from stock 3.

## Bindings

**A blocked batch has nothing to call.** When the plan marks the batch `blocked`, or lists the batch or one of its modules under `blocked`, `resolveHybrid` gives no operations, routes or root candidates, and one `batch-blocked` diagnostic. Its `reasons` are the plan's error codes for those modules, such as `component-over-budget`. A planner that blocked the batch already said it cannot be generated as it is, so running it would test the wrong thing.

**A migrated operation may call only what its plan imports.** For each module of the batch, every required import edge gives one dependency per imported name:

| The imported module is | Dependency key | Route |
|---|---|---|
| In the same batch (a cycle peer) | `<its target prompt>#<name>` | `prompt`, marked `candidate` |
| An active prompt (route `prompt` in the plan; a `// Prompt:` header alone stays `code`) | `<its prompt>#<name>` | `prompt` |
| Code | `<module path>#<name>` | `code` |
| In a prerequisite batch, not yet published | `<module path>#<name>` | `code`, with `prerequisite` set to that batch |

A module in a prerequisite batch is still the original code until its own batch is published. Mina selects checkout and pricing together, so pricing moves to its own batch, `batch:src/pricing.js`, which checkout waits for. Checkout still calls `src/pricing.js#quote` as `code`, pinned to the files of that batch and the code those files call. When a prerequisite batch, or one it waits for, is blocked or calls a prompt, its code cannot be pinned. The route then gives `prerequisite-pending`, and every operation that calls it is blocked. A prerequisite that reaches files, processes or the network still needs an adapter, as any other code does.

`called_interfaces` gives each dependency's parameter names, domain errors and contract digest. It leaves out imported names that a prompt cannot call: a constant, a class, a wrapped function, a rest parameter or a re-export. Each gives a `not-callable` warning, which does not block the operation. `declared_resources` and `bindings` give the resources its code routes reach.

A code route also has an `evidence_key`: the sha256 of its plan pins, the build inputs and its resource digests. A migrated operation's `evidence_key` combines those of its code routes. So replacing `src/db.js` gives checkout a new `evidence_key`, while the plan still schedules no migration of `src/db.js`.

## Resources

**The person's resource settings stay in the host.** Each setting has a `kind`, an `adapter` module and `grants`:

| `kind` | Setting | Each scenario gets |
|---|---|---|
| `simulation` | `seed.tables` (`columns`, `rows`) or `seed.sql` | A new in-memory SQLite database built from the seed |
| `sqlite` | `database`, a local file | A copy of the file, deleted when the scenario closes. The file itself is only read, so code that commits cannot change it |
| `remote` | `url` | Nothing: it is refused before any offline run |

Only `binding_id`, `resource`, `mode` (`simulation`, `local` or `remote`), `grants` and a `digest` of the setting and seed leave the host. Paths, addresses, credentials and seed rows never do.

**A requested resource that is not usable blocks its consumers, and nothing stands in for it.** A missing local file gives `resource-unavailable`. A remote database gives `remote-binding-offline`, because a live run must be separate and is not offered here. A code route whose pins reach the network, files or processes with no adapter gives `undeclared-effect`. Each blocks only the routes that use it and the migrated operations that call them.

## The setup for the shared Host

**`doorSetup` turns the code routes into what the shared `pdd.door.v2` Host needs.** It gives one setup frame, one isolated database per resource, and the routes that the Host may call. It starts nothing. For Mina's plan it gives:

- `setup.modules`: `src/inventory.js` as `prompts/inventory.prompt.md` with `reserve` and its parameters `sku` and `qty`, and `src/db.js` as `prompts/db.prompt.md`, which the database `inventory-db` answers.
- `setup.file_hashes`: the hash of each pinned file and build input. The Host refuses a changed file with `door-hash-mismatch`.
- `setup.declared_errors`: `OUT_OF_STOCK`. `setup.imports`: import aliases such as `@/db`. A relative import needs no entry.
- `databases`: the seed as SQL, or the path of the local file, which the Host copies. `routes`: `reserve` may use `sql.local_query` on `inventory-db` with its grants.

A blocked route is left out. When anything else is wrong, `ok` is false, there is no setup, and `diagnostics` says why:

- the batch calls no code that can run → `no-code-route`
- the prompt would call the database module itself → `adapter-called`
- two files would have one prompt path → `prompt-path-taken`
- one alias means two files → `import-ambiguous`
- a seed row holds anything but `null`, numbers and text → `resource-invalid`
- the setup has more than 256 modules, pinned files, aliases or error codes → `setup-too-large`

The Host has no rule for `undefined`: it gives `null`. It does not block the network yet, so code that catches a failed network call can still give a wrong answer there. `createCodeExecutor` stays until captured cases run through the Host.

## Running pinned code

**Code runs only after every pin matches.** Before each call the executor checks the route's pins, the plan's build inputs and its resource digests. A change gives `source-changed` or `resource-changed`, and no process starts.

The call runs in `node --permission --allow-fs-read=<root>`, with an empty environment. That process cannot write files, start processes or workers, or load native addons. A guard also turns off network calls (`fetch`, `net`, `http`, `dns` and the like), so this holds on Node versions whose permission model does not cover the network. It turns off the built-in SQLite driver too, which can write files that the permission model does not see. Every workspace file it loads must match its pin, outside `node_modules/`.

An adapter module is replaced by a stub. Each function it exports sends the call to the host, which runs it against the scenario's database: `query`, `all` and `run` give rows or `{ "changes": n }`, and `get` gives one row or `null`. A statement that gives rows returns them, including `insert ... returning`. A statement that starts with anything but `select`, `with` or `values`, after any comment, is a write and needs the `write` grant. Without that grant the database is read-only as well, so a delete that starts with `with` is refused too. Other exports, such as a constant, are left out of the stub, so code that imports one does not load.

**JS `undefined` is not JSON `null`.** A host maps it to `null` only for an operation listed in `results`, keyed `path#operation`, such as `{ "src/inventory.js#reserve": { "undefined": "null" } }`. The rule is part of that route's `undefined_result` and its `evidence_key`. Without a rule, the outcome is refused, not guessed.

Input keys fill the parameters with the same names. A TypeScript type or a default value does not change a name: `sku: string, qty: number = 1` takes `sku` and `qty`. A destructured parameter is named by its position, such as `arg0` for `{ sku, qty }: Line`. TypeScript's `this` parameter is a type, so it has no name. A parameter whose key is missing is left out of the call, so `qty` above is 1. A rest parameter such as `...lines` has no name, so the route gives `input-invalid`, and so does an input with any other key.

Each import loads from the file the plan resolved it to, which `links` lists by file and import. So `./db` without an extension, or a mapped alias, loads the same file the plan pinned.

| The code | Outcome |
|---|---|
| Returns a JSON value | `returned` with that value |
| Returns `undefined`, and its result rule is `{ "undefined": "null" }` | `returned` with `null` |
| Returns `undefined` with no such rule | `unknown`, `result-undefined` |
| Returns anything else | `unknown`, `result-invalid` |
| Throws an error whose `code` or message is one of the module's domain errors | `domain-error` with that code, such as `OUT_OF_STOCK` |
| Reaches the network, files or processes, even if it catches the error | `refused`, `isolation-refused` |
| Goes on without waiting for a resource call | `unknown`, `effect-not-awaited` |
| Loads a file the plan does not run as code, such as one that is already a prompt | `refused`, `not-local-code` |
| Throws anything else | `unavailable`, `code-error` |
| Runs past the time limit | `unknown`, `timeout`, or `uncertain-effect` after a write, with `retry: false` |

Receipts list each resource call with its call ID, `binding_id`, access, a statement digest and a row or change count. They hold no SQL text, parameters or rows.

## Who routes the calls

**This module never chooses a route.** The Runtime Client dispatcher behind `pdd.door.v2` chooses each call's route and owns the validation decision. Prompts run on the hosted Prompt Runtime, and local code runs on the developer's machine through this executor and its resource adapters. A local artifact cannot stand in for a fresh hosted run, so this module has no production dispatcher. The tests drive the executor with a small local dispatcher kept with the tests.

Client JIT discovery takes the bindings through `discoverOperations({ sources, hybrid })`: a bound operation gets its dependencies, interfaces and resources, and its profile adds `nested-call` and `simulated-resource`. A Story step may give the outcomes of its nested calls in `dependencies`, keyed `path#operation`, and of its effects in `effects`. These become the vector's validator-only outcomes. Without bindings, discovery is unchanged.

It says no when:

- the plan is not `pdd.migration-plan.v1` → `plan-invalid`
- the batch is not in the plan → `unknown-batch`
- the plan blocks the batch → `batch-blocked`
- a prerequisite batch cannot run as pinned code → `prerequisite-pending`
- a resource setting is incomplete or two share an adapter → `resource-invalid`
- a result rule names no code route of the batch, or is not `{ "undefined": "null" }` → `result-rule-invalid`
- a local database file is missing or a simulation has no seed → `resource-unavailable`
- a resource is remote → `remote-binding-offline`
- code reaches an outside resource with no adapter → `undeclared-effect`
- this Node has no permission model → `isolation-unavailable`
- a pinned file or build input changed → `source-changed`
- a resource changed since the bindings → `resource-changed`
- a call is not a declared code route → `undeclared-call`
- the input does not fit the parameter names → `input-invalid`
- a call is nested deeper than the depth limit, 8 by default → `depth-limit`
- a write lacks the `write` grant → `grant-denied`
- code loads a file that the plan does not run as code → `not-local-code`
- code goes on without waiting for a resource call → `effect-not-awaited`
