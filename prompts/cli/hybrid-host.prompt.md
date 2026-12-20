---
kind: native-only
reason: Running pinned code in permission-limited child processes, module load hooks, SQLite transactions and timeouts need verification against real processes and files.
---

# Hybrid host

Lets a migrated prompt call other prompts and the code that has not moved yet, in one test. It gives each migrated operation its declared calls and resource bindings, runs pinned code offline, and records which route each call took.

A migrated prompt still calls code that stays behind, and that code may reach a database. If the host ran whatever is on disk, a changed file or a hidden network call could pass as evidence. If it quietly swapped a missing database for test data, a test could pass against the wrong thing. So every call must be declared, every code file must match the plan, and every resource must be one the person approved.

**In short**
- Starts when a host calls `resolveHybrid` with a [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan), a batch ID, approved resources and result rules. There is no CLI command yet.
- Limits: 5,000 ms and 256 KiB of messages per code call, call depth 8, 256 resource calls per code call, by default.
- When it says no: the call gets a `refused`, `unavailable` or `unknown` outcome with a named code. Nothing falls back to another route, and an unknown end after a write is never retried.

![Inputs, outputs and dependencies of cli/hybrid-host](../../.pdd/cards/cli/hybrid-host.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolveHybrid` | `{ root, plan: MigrationPlan, batch, resources, results }` | `{ schema: "pdd.hybrid-bindings.v1", ok, plan_id, batch, root_candidates, operations, routes, resources, build_inputs, diagnostics }` | — | `fs.read` |
| `createCodeExecutor` | `{ root, hybrid, resources, limits? }` | `{ isolation, openScenario, check }` | — | `node.exec`, `sqlite.open` |
| `openScenario().call` | `{ path, operation, input, call_id?, depth?, signal? }` | `{ outcome, evidence }` | — | `node.exec`, `sqlite.open` |
| `createHybridDispatcher` | `{ hybrid, scenario, prompts, limits? }` | `{ run, log }` | — | — |
| `artifactPrompts` | `{ moduleHost, artifacts, limits? }` | `{ has, run }` | — | `vm.exec` |
| `paramNames` | `signature: text` | `text[] \| null` | — | — |

## External ports

- `fs.read`
- `node.exec`
- `sqlite.open`
- `vm.exec`

## Dependencies

- [Migration plan](migration-plan.prompt.md)
- [Migration batch](migration-batch.prompt.md)
- [Client JIT host](client-jit-host.prompt.md)
- [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan)

</details>

## Checking out with Mina

Mina's plan migrates `src/checkout.js`. Pricing is already an active prompt, and `src/inventory.js` stays as code. Inventory reads stock through `src/db.js`, which throws "no database configured" on its own. Mina approves one resource: `inventory-db`, a simulation with adapter `src/db.js`, grants `read` and `write`, and one seed row, tea with stock 3.

`resolveHybrid` gives checkout two calls: `prompts/pricing.prompt.md#quote` as `prompt` and `src/inventory.js#reserve` as `code`, with the `inventory-db` binding. One scenario checks out 2 teas at $3. Checkout runs as local JIT, inventory runs as pinned code against a fresh copy of the seed, and pricing runs as local JIT. The result is `{"total": 6}`, and the log lists each call with its route, depth and grants. A second checkout of 2 teas in the same scenario gives `OUT_OF_STOCK`. A new scenario starts again from stock 3.

## Bindings

**A migrated operation may call only what its plan imports.** For each module of the batch, every required import edge gives one dependency per imported name:

| The imported module is | Dependency key | Route |
|---|---|---|
| In the same batch (a cycle peer) | `<its target prompt>#<name>` | `prompt`, marked `candidate` |
| An active prompt (route `prompt` in the plan; a `// Prompt:` header alone stays `code`) | `<its prompt>#<name>` | `prompt` |
| Code | `<module path>#<name>` | `code` |

`called_interfaces` gives each dependency's parameter names, domain errors and contract digest. `declared_resources` and `bindings` give the resources its code routes reach.

A code route also has an `evidence_key`: the sha256 of its plan pins, the build inputs and its resource digests. A migrated operation's `evidence_key` combines those of its code routes. So replacing `src/db.js` gives checkout a new `evidence_key`, while the plan still schedules no migration of `src/db.js`.

## Resources

**The person's resource settings stay in the host.** Each setting has a `kind`, an `adapter` module and `grants`:

| `kind` | Setting | Each scenario gets |
|---|---|---|
| `simulation` | `seed.tables` (`columns`, `rows`) or `seed.sql` | A new in-memory SQLite database built from the seed |
| `sqlite` | `database`, a local file | The file inside a transaction, rolled back when the scenario closes |
| `remote` | `url` | Nothing: it is refused before any offline run |

Only `binding_id`, `resource`, `mode` (`simulation`, `local` or `remote`), `grants` and a `digest` of the setting and seed leave the host. Paths, addresses, credentials and seed rows never do.

**A requested resource that is not usable blocks its consumers, and nothing stands in for it.** A missing local file gives `resource-unavailable`. A remote database gives `remote-binding-offline`, because a live run must be separate and is not offered here. A code route whose pins reach the network, files or processes with no adapter gives `undeclared-effect`. Each blocks only the routes that use it and the migrated operations that call them.

## Running pinned code

**Code runs only after every pin matches.** Before each call the executor checks the route's pins, the plan's build inputs and its resource digests. A change gives `source-changed` or `resource-changed`, and no process starts.

The call runs in `node --permission --allow-fs-read=<root>`, with an empty environment. That process cannot write files, start processes or workers, or load native addons. A guard also turns off network calls (`fetch`, `net`, `http`, `dns` and the like), so this holds on Node versions whose permission model does not cover the network. Every workspace file it loads must match its pin, outside `node_modules/`.

An adapter module is replaced by a stub. Each of its exports sends the call to the host, which runs it against the scenario's database: `query`, `all` and `run` give rows or `{ "changes": n }`, and `get` gives one row or `null`. A statement that does not start with `select` or `with` is a write and needs the `write` grant.

**JS `undefined` is not JSON `null`.** A host maps it to `null` only for an operation listed in `results`, keyed `path#operation`, such as `{ "src/inventory.js#reserve": { "undefined": "null" } }`. The rule is part of that route's `undefined_result` and its `evidence_key`. Without a rule, the outcome is refused, not guessed.

Input keys fill the parameters with the same names. An input with any other key gives `input-invalid`.

| The code | Outcome |
|---|---|
| Returns a JSON value | `returned` with that value |
| Returns `undefined`, and its result rule is `{ "undefined": "null" }` | `returned` with `null` |
| Returns `undefined` with no such rule | `unknown`, `result-undefined` |
| Returns anything else | `unknown`, `result-invalid` |
| Throws an error whose `code` or message is one of the module's domain errors | `domain-error` with that code, such as `OUT_OF_STOCK` |
| Reaches the network, files or processes | `refused`, `isolation-refused` |
| Throws anything else | `unavailable`, `code-error` |
| Runs past the time limit | `unknown`, `timeout`, or `uncertain-effect` after a write, with `retry: false` |

Receipts list each resource call with its call ID, `binding_id`, access, a statement digest and a row or change count. They hold no SQL text, parameters or rows.

## Routing a scenario

**The root of a run is always a migrated candidate, and it runs as a prompt.** The dispatcher runs it with local JIT and answers its nested calls:

- A call its caller did not declare gives `undeclared-call`.
- A `prompt` dependency runs its local artifact. A candidate with no artifact gives `candidate-unavailable`. A migrated module's original code never stands in, and a code call to it gives `self-validation`.
- A `code` dependency runs through the scenario's executor.
- A call deeper than `maxDepth` gives `depth-limit`.

The log lists every call with `call_id`, `parent`, `depth`, `path`, `operation`, `route` (`local-jit`, `code` or `none`) and `status`. Code calls also list `evidence_key`, `isolation` and `grants`.

The Runtime Client still chooses eligible routes and owns the validation decision. Client JIT discovery takes the bindings through `discoverOperations({ sources, hybrid })`: a bound operation gets its dependencies, interfaces and resources, and its profile adds `nested-call` and `simulated-resource`. A Story step may give the outcomes of its nested calls in `dependencies`, keyed `path#operation`, and of its effects in `effects`. These become the vector's validator-only outcomes. Without bindings, discovery is unchanged.

It says no when:

- the plan is not `pdd.migration-plan.v1` → `plan-invalid`
- the batch is not in the plan → `unknown-batch`
- a resource setting is incomplete or two share an adapter → `resource-invalid`
- a result rule names no code route of the batch, or is not `{ "undefined": "null" }` → `result-rule-invalid`
- a local database file is missing or a simulation has no seed → `resource-unavailable`
- a resource is remote → `remote-binding-offline`
- code reaches an outside resource with no adapter → `undeclared-effect`
- this Node has no permission model → `isolation-unavailable`
- a pinned file or build input changed → `source-changed`
- a resource changed since the bindings → `resource-changed`
- a call is not declared → `undeclared-call`
- a candidate has no local artifact → `candidate-unavailable`
- a migrated module's code is called → `self-validation`
- a write lacks the `write` grant → `grant-denied`
