---
kind: native-only
reason: Running original code in isolated child processes against fresh resource copies needs verification against real processes, files and databases.
---

# Case capture

Runs the original code of one migration batch on the developer's machine and freezes what it did as cases, before any prompt is written. The frozen cases are the only source of tests for the new prompt.

If tests came from the model that writes the prompt, a wrong prompt could pass its own tests. So the original code is run first, twice from a clean state each time, and only results that repeat exactly are kept. A result that disagrees with an approved expectation is never kept as new truth.

**In short**
- Starts when a host calls `captureCases` with a [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan), a batch ID and case specs. There is no CLI command.
- Limits: each case runs `2` times by default, never fewer. Each run uses a new process, a new copy of its resources and a later clock.
- When it says no: no record is frozen. The result has `ok: false`, `inventory: null` and one diagnostic per problem.

![Inputs, outputs and dependencies of cli/case-capture](../../.pdd/cards/cli/case-capture.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `captureCases` | `{ root, plan: MigrationPlan, batch, cases, resourceSets?, results?, runs?, limits? }` | `{ schema: "pdd.case-capture.v1", ok, plan_id, batch, inventory: CaseInventory \| null, diagnostics }` | — | `executor.call`, `fs.read` |
| `resolveCapture` | `{ root, plan, batch, resources?, results? }` | hybrid bindings plus `original` route keys | — | `fs.read` |

## External ports

- `executor.call`
- `fs.read`

## Dependencies

- [Hybrid host](hybrid-host.prompt.md)
- [Migration batch](migration-batch.prompt.md)
- [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan)
- [CaseInventory](../../contracts/lint-and-prove.md#caseinventory)

</details>

## Capturing checkout with Mina

Mina wants to move `src/checkout.js` into a prompt. She gives six case specs and three resource sets: a simulated shop database with three teas, one with one tea, and one with three teas and two cakes. With three teas, buying two at $7 returns `{"total": 14}`. It reads `tea`, subtracts `2` for `tea`, and leaves one tea. With one tea, the same order fails with `OUT_OF_STOCK`, reads once, writes nothing and leaves the stock as it was. Buying exactly the three teas left succeeds and leaves none. One tea and two cakes cost 15 and leave two teas and no cake. An unknown product fails with `OUT_OF_STOCK`. Her last case, two lines of one tea each, is a held-out challenge and returns `{"total": 14}`.

These cases tell apart six simple bugs: subtracting one instead of the quantity, refusing exactly the remaining stock, writing the wrong product, ignoring the second line, selling an unknown product, and skipping the write. Each one changes an outcome, a call's parameters or the stock left.

Each case runs twice, each time in a new process with a new copy of its database, and the second time with the clock more than a year ahead. Both runs match, so the result is `ok: true` with a frozen `pdd.case-inventory.v1` record. Capturing again with the same code and specs gives the same `inventory_id`. The migration batch then generates checkout's prompt from it.

## What a case spec gives

A spec is what to run, not what it returns. It has a kebab-case `case_id`, the batch `module`, an `origin` (`existing-test`, `contract`, `request`, `reviewed` or `challenge`), a `ref` to where it came from, a `summary`, `held_out`, an optional `resource_set` and `initial_world`, and its `steps`. Each step has a `step_id`, an `operation` the module exports as a function, and a literal `input` keyed by parameter name.

A step may also carry `expect`: a whole outcome that a person already approved, such as a step of an existing test. A spec that names another module, an operation the module does not export, or a duplicate ID gives `case-invalid`.

## Running the original code

**The original code runs only through the hybrid host's executor, with every file it loads pinned.** For each function the batch's modules export, capture makes one original-code route. Its pins are the batch's files and every file of the code it calls, such as `src/db.js` behind inventory. Its domain errors are those of the batch and the contracts it calls. Nothing else runs: no command found in the repository, and no code made from a candidate.

The code runs offline in `node --permission`, as the hybrid host describes. Network, file writes and child processes are refused. A declared adapter, such as the shop database, reaches only the resource in the case's resource set. A `remote` resource is never reached, so capture never writes to production.

**Nothing runs when the plan or a binding says no.** A batch the plan blocks, such as one over its size limit, gets no routes. Capture checks every resource set's bindings first. If the batch is blocked or a binding fails, it returns those diagnostics, such as `batch-blocked` or `remote-binding-offline`, and starts no process.

A batch that calls an active prompt has no whole original code to run. Its routes are blocked with `prompt-dependency`, and capture returns `capture-blocked` before any process starts.

A module the batch imports from a prerequisite batch, such as `pricing` selected together with `checkout`, is still the original code. It runs as pinned code, like any other code the batch calls.

## Freezing only what repeats

**A case is frozen only when every run finishes with a result or a domain error, and every run gives the same outcomes, resource calls and resulting state.** Each run of a case opens a new scenario: a new process, and a new copy of each resource. Steps of one case share both, so a second purchase sees the first one's write, and a counter that the code keeps in memory goes on counting.

**Each further run has a later clock, so an answer that holds a date is not frozen as a fact.** The clock moves by 400 days, 5 hours, 7 minutes and 11 seconds per run, so the year, month, day, weekday, hour and minute all differ. It moves for `Date`, `Intl`, `Temporal` and `performance.timeOrigin` in the code, and for `current_timestamp` and `'now'` in SQLite. A date that the case itself gives stays as it is. When the runs differ, one more run at the first run's time shows whether the clock is the reason.

For example: a `quote` that returns today's date with the total gives two different dates. It gives `unstable-case` with `cause: "clock"`.

**Counts are not enough.** Subtracting one instead of the quantity still reads once and writes once. So capture runs the executor with `trace: true` and keeps, for each step:

- `effects`: the successful reads and writes on each resource of the case, with `0` written out.
- `trace`: each successful resource call in order, as `resource`, `access`, `args` (the statement's parameters, such as `[2, "tea"]`) and `result` (the rows or `{ "changes": n }`). For a resource that is not a simulation, `result` is `{ "sha256": ... }` instead of rows.

**Each step also keeps `calls`: every call that the batch's code made to code outside the batch, in order.** The migration batch needs them to answer the calls a prompt makes. Each has `module`, `operation`, `input` keyed by parameter name, and the whole `outcome`. A call that returns nothing answers `null`. For example, buying two teas records `reserve` with `{ "sku": "tea", "qty": 2 }`, then `quote` with the lines and `14`. With one tea left, it records only `reserve`, with `OUT_OF_STOCK`.

Recording never makes a case unstable, and never guesses:

- A call keeps only `module` and `operation` when a value is not JSON, when it differs between runs, such as a time, when the call throws another error or never ends, or when the case uses a resource that is not a simulation.
- A step has no `calls` when one could be missed: a file loaded with `require`, a different list of calls on each run, or a list of names over 64 KB.

It also reads each resource's tables before the first step and after the last, with the scenario's `snapshot`. Two runs are compared on all of this.

For example: a `quote` that adds `Date.now()` gives different totals on its two runs. It gives `unstable-case`, and nothing is frozen.

It says no when:

- the plan is not `pdd.migration-plan.v1` → `plan-invalid`
- the batch is not in the plan → `unknown-batch`
- `runs` is less than `2` → `runs-invalid`
- no specs are given → `cases-required`
- a result rule names an operation outside the batch → `result-rule-invalid`
- a spec is malformed → `case-invalid`
- the batch is blocked in the plan → `batch-blocked`, and a binding fails → its code, such as `resource-unavailable` or `remote-binding-offline`; no process starts
- a route of the batch is blocked, such as by `prompt-dependency` → `capture-blocked`; no process starts
- a step is refused, times out or throws an error that is not a domain error → `capture-failed`, with the executor's code, such as `source-changed` or `isolation-refused`
- the runs of a case differ → `unstable-case`, with `cause: "clock"` when only the time made them differ
- a step's outcome differs from its `expect` → `observation-conflict`, listing both

**An approved expectation is never overwritten by what the code does now.** A conflict keeps the approved value, shows the observed one next to it, and freezes nothing, so a person decides whether the code or the expectation is wrong.

## The frozen record

The record is a [CaseInventory](../../contracts/lint-and-prove.md#caseinventory) for the batch's plan, batch ID and batch key. Its `sources` are every pinned file and build input the cases ran. Each case keeps its spec fields, `runs`, and each step's whole outcome, `effects`, `trace` and `calls`.

Each case also keeps its starting state in `resources` and its resulting state in `final_resources`, one entry per resource, in the same shape:

- `resource` and `mode`, and in `resources` the binding `digest`.
- `state_digest`: the sha256 of the resource's tables, so the two states compare directly. A refusal leaves it unchanged.
- `tables`: the rows themselves, as `{ columns, types?, rows }`, only for a `simulation`. `types` are the declared column types, because SQLite computes with them: `799 / 100` is `7` in an integer column and `7.99` in one without a type. Its seed is declared test data. A local database is kept as a digest only, and a path is never kept.

The migration batch copies these into the local comparison record beside each staged test, so discovery can give each vector its own starting stock.

Before returning it, capture checks the record the same way the migration batch will. Missing cases, `thin-coverage` and `missing-challenge` are returned as diagnostics, and nothing is frozen.
