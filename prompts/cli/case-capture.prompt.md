---
kind: native-only
reason: Running original code in isolated child processes against fresh resource copies needs verification against real processes, files and databases.
---

# Case capture

Runs the original code of one migration batch on the developer's machine and freezes what it did as cases, before any prompt is written. The frozen cases are the only source of tests for the new prompt.

If tests came from the model that writes the prompt, a wrong prompt could pass its own tests. So the original code is run first, twice from a clean state each time, and only results that repeat exactly are kept. A result that disagrees with an approved expectation is never kept as new truth.

**In short**
- Starts when a host calls `captureCases` with a [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan), a batch ID and case specs. There is no CLI command.
- Limits: each case runs `2` times by default, never fewer. Each run uses a new process and a new copy of its resources.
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

Mina wants to move `src/checkout.js` into a prompt. She gives three case specs and two resource sets: a simulated shop database with three teas, and one with one tea. With three teas, buying two at $7 returns `{"total": 14}`, reads once and writes once. With one tea, the same order fails with `OUT_OF_STOCK`, reads once and writes nothing. Her third case, two lines of one tea each, is a held-out challenge and returns `{"total": 14}`.

Each case runs twice, each time in a new process with a new copy of its database. Both runs match, so the result is `ok: true` with a frozen `pdd.case-inventory.v1` record. Capturing again with the same code and specs gives the same `inventory_id`. The migration batch then generates checkout's prompt from it.

## What a case spec gives

A spec is what to run, not what it returns. It has a kebab-case `case_id`, the batch `module`, an `origin` (`existing-test`, `contract`, `request`, `reviewed` or `challenge`), a `ref` to where it came from, a `summary`, `held_out`, an optional `resource_set` and `initial_world`, and its `steps`. Each step has a `step_id`, an `operation` the module exports as a function, and a literal `input` keyed by parameter name.

A step may also carry `expect`: a whole outcome that a person already approved, such as a step of an existing test. A spec that names another module, an operation the module does not export, or a duplicate ID gives `case-invalid`.

## Running the original code

**The original code runs only through the hybrid host's executor, with every file it loads pinned.** For each function the batch's modules export, capture makes one original-code route. Its pins are the batch's files and every file of the code it calls, such as `src/db.js` behind inventory. Its domain errors are those of the batch and the contracts it calls. Nothing else runs: no command found in the repository, and no code made from a candidate.

The code runs offline in `node --permission`, as the hybrid host describes. Network, file writes and child processes are refused. A declared adapter, such as the shop database, reaches only the resource in the case's resource set. A `remote` resource is never reached, so capture never writes to production.

A batch that calls an active prompt has no whole original code to run. Its routes are blocked with `prompt-dependency`.

## Freezing only what repeats

**A case is frozen only when every run finishes with a result or a domain error, and every run gives the same outcomes and the same resource calls.** Each run of a case opens a new scenario: a new process for each step, and a new copy of each resource. Steps of one case share that scenario, so a second purchase sees the first one's write.

A step's `effects` count the successful reads and writes on each resource of the case, with `0` written out. Two runs are compared on outcomes, and on every resource call in order with its statement digest and row or change count.

For example: a `quote` that adds `Date.now()` gives different totals on its two runs. It gives `unstable-case`, and nothing is frozen.

It says no when:

- the plan is not `pdd.migration-plan.v1` → `plan-invalid`
- the batch is not in the plan → `unknown-batch`
- `runs` is less than `2` → `runs-invalid`
- no specs are given → `cases-required`
- a result rule names an operation outside the batch → `result-rule-invalid`
- a spec is malformed → `case-invalid`
- a step is refused, times out or throws an error that is not a domain error → `capture-failed`, with the executor's code, such as `resource-unavailable`, `source-changed` or `isolation-refused`
- the runs of a case differ → `unstable-case`
- a step's outcome differs from its `expect` → `observation-conflict`, listing both

**An approved expectation is never overwritten by what the code does now.** A conflict keeps the approved value, shows the observed one next to it, and freezes nothing, so a person decides whether the code or the expectation is wrong.

## The frozen record

The record is a [CaseInventory](../../contracts/lint-and-prove.md#caseinventory) for the batch's plan, batch ID and batch key. Its `sources` are every pinned file and build input the cases ran. Each case keeps its spec fields, its resources as `resource`, `mode` and `digest` (never a path or a seed row), `runs`, and each step's whole outcome and `effects`.

Before returning it, capture checks the record the same way the migration batch will. Missing cases, `thin-coverage` and `missing-challenge` are returned as diagnostics, and nothing is frozen.
