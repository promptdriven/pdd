---
kind: native-only
reason: Atomic folder swaps, abort signals and an outside model provider need verification against real files and processes.
---

# Migration batch

Turns one batch of a migration plan into a staged candidate: a prompt, a Story and `prompt-runtime.program-scenario.v1` tests for each module. Every test comes from cases frozen from the original code before any prompt exists.

A model that writes both the prompt and its tests can agree with itself and still be wrong. So the cases are captured and frozen first, the model writes only the prompt and the Story's prose, and it never sees a case. Staging outside the active tree keeps the running code and approved files safe while a person reviews the candidate.

**In short**
- Starts when a host calls `generatePromptBatch` with a [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan), a batch ID and a frozen [CaseInventory](../../contracts/lint-and-prove.md#caseinventory) for that batch. There is no CLI command.
- Limits: 2 provider attempts by default. Each operation needs cases from 2 different starting states or inputs, and the batch needs 1 held-out challenge case.
- When it says no: approved files and a person's staged edits stay as they are. A problem with the plan, the cases, the targets or an approved test is found before any provider call. The result has `status` `blocked` or `cancelled` and named diagnostics.

![Inputs, outputs and dependencies of cli/migration-batch](../../.pdd/cards/cli/migration-batch.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `generatePromptBatch` | `{ root, plan: MigrationPlan, batch, cases: CaseInventory, provider, signal?, limits? }` | `{ schema: "pdd.migration-batch.v1", status, ok, plan_id, batch, inventory_id, stage_dir, staged, operations, diagnostics, provider_calls, previous_dir? }` | — | `provider.generate`, `fs.read`, `fs.write` |
| `checkOutcome` | `{ check, outcome }` | `{ agree, observed } \| null` | — | — |
| `localComparisonPath` | `test_path` | `text` | — | — |
| `checkCaseInventory` | `{ record: CaseInventory, plan, batch }` | `diagnostic[]` | — | — |
| `inventoryId` | `CaseInventory` | `text` | — | — |
| `stagedSources` | `{ root, stage_dir }` | `{ path, bytes }[]` | — | `fs.read` |

## External ports

- `provider.generate`
- `fs.read`
- `fs.write`

## Dependencies

- [Migration plan](migration-plan.prompt.md)
- [Client JIT host](client-jit-host.prompt.md)
- [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan)
- [CaseInventory](../../contracts/lint-and-prove.md#caseinventory)
- [LocalComparison](../../contracts/lint-and-prove.md#localcomparison)

</details>

## Moving checkout with Mina

Mina has a plan whose batch `batch:src/checkout.js` holds `src/checkout.js`. It calls `pricing.js#quote` and `inventory.js#reserve` as code. Her frozen cases say: with three teas, buying two at $7 gives `{"total": 14}`, reads once and writes once. With one tea, the same order fails with `OUT_OF_STOCK` and writes nothing. A third case, two lines of one tea each, is a held-out challenge.

The provider gets the checkout code, its exports and the contracts it calls. It writes the prompt and a Story title and role line. PDD writes the Story's criteria and one test per case from the frozen cases. The result is `staged`, with `prompts/checkout.prompt.md`, `user_stories/checkout.md` and three tests, such as `tests/runtime/checkout.buy-two-of-one.json`, under `.pdd/migrate/staged/src-checkout.js/`. The reads and writes each case saw go beside them, in `.pdd/local-comparison/tests/runtime/checkout.buy-two-of-one.json`. `pdd lint` passes on that folder. `src/` and the repository's `prompts/` are unchanged.

## Frozen cases come first

**Without a frozen case inventory that covers the batch, nothing is generated and no provider is called.** The cases come from the capture of the original code (#4262). Each case has its starting state, the resources it ran with, its steps, and for each step a whole outcome: a returned result, or a domain error code.

It says no, before any provider call, when:

- no cases are given → `cases-required`
- the record is not a `pdd.case-inventory.v1`, its `inventory_id` does not match its content, or a case or step is malformed → `cases-invalid`
- the cases were frozen for another plan, batch or batch key → `cases-stale`
- a case ran fewer than 2 times from a clean state → `unconfirmed-case`
- a case that uses a resource has a step with no observed reads and writes → `missing-effect-observation`
- a step's `trace` or `calls`, or a case's `final_resources` is malformed → `cases-invalid`
- an operation of the batch has no case → `missing-case`
- an operation has cases from only one starting state and input → `thin-coverage`
- the batch has no held-out challenge case → `missing-challenge`

A step with only a partial check, such as `/total` alone, is malformed. A partial check cannot tell a right prompt from a wrong one.

Three fields are optional, for richer capture (#4268). A step may have `trace`: each resource call in order, as `{ resource, access: "read" | "write", args: [JSON], result?: JSON }` and no other keys. A case may have `final_resources`: the resources after the case, in the same `{ resource, ... }` shape as `resources`. A step may have `calls`: each call to code outside the batch in order, as `{ module, operation, input, outcome }`, with `input` keyed by parameter name. A call whose values are not plain JSON has only `module` and `operation`. None of the three is required. The count form of `effects` stays valid.

For example: a suite whose only cases are two empty carts from the same seed gives `thin-coverage`, because nothing in it buys anything.

## What the provider sees

**The provider never sees a case, a test file or an expected value.** Its request holds the batch's module code, exports, domain errors and effects, the target prompt paths, the names and exports of the contracts the batch calls, and `ports`: the name a prompt lists each called function under, as `{ port, module, operation }`. Held-out cases stay held out because no case is ever sent.

The provider returns, for every module in the batch, `prompt`, `story.title` and `story.role`. A reply that carries `cases`, `expected`, `expected_error` or `checks` is invalid.

PDD retries an invalid reply or a provider error up to `max_attempts` times. It does not retry a reply that leaves out a module.

## Tests and Story criteria

Each case becomes one scenario file, `<slug>.<case_id>.json`, in `test/runtime/` if it exists, else `tests/runtime/`. Its criterion has ID `<case_id>` and text `**<case_id>** <summary>`, its starting world is the case's `initial_world` plus the rows of each simulated resource, as `{ "inventory-db": { "items": [{ "sku": "tea", "stock": 1 }] } }`, and each step gets one `equals` check: the whole result, or the error code at `/code`. A test of a prompt that lists ports starts from their answers instead, as the next section says. Steps hold only `step_id`, `entry_path`, `operation`, `input` and `checks`, the keys the scenario compiler accepts, so `pdd lint` passes on the staged tree.

**A test states the stock it starts from.** Buying two teas gives `{"total": 14}` from three in stock and `OUT_OF_STOCK` from one, so without the stock the two tests would contradict each other. Only seeds that a person wrote go into a test. Rows from a real database (`mode: "local"`) stay in the local comparison record.

The Story lists every case of the module as a numbered criterion, `**<case_id>** <summary>`, in inventory order. That is the same text as the test's criterion, which `pdd lint` requires. Held-out cases are in the tests and the Story. They are only kept from the provider.

## Calls to code outside the batch

**When a prompt lists a call under `## External ports`, its tests answer that call as the original code did.** The port name is the file name and the function, such as `pricing.quote` for `quote` of `src/pricing.js`. Two called modules with the same file name use their whole path, such as `web-pricing.quote`. A bare `pricing` lists all its functions.

For each listed port, the test's `simulation` has a `fixture.lookup` with one answer per different input, from the case's `calls`:

- A result is given as it was. A domain error is given as `{ "error": { "code": "OUT_OF_STOCK" } }`, the shape a prompt gets when a prompt it calls fails.
- A call that the original code never made in this case is logged under `pdd_unexpected_calls`, with `port.write`. An empty list of answers would not do: the runtime gives the prompt an error, does not count the call and goes on.
- When the same input got different answers, every call is listed in order with a `call_index`, counted at `/pdd_call_counts/<port>` in the starting world.

**Each step also checks how often each listed port is called**, such as `["calls", "inventory.reserve", "=", 1]`. The answer alone cannot tell a right prompt from one that takes the stock twice, or never takes it. A port that two prompts of a batch list gets no such check.

**Such a test holds no stock rows.** The prompt reaches the stock only through its ports, so their answers say what it starts from, and `pdd lint` refuses rows that no port reads. The rows stay in the local comparison record.

For example: with one tea left, buying two makes `inventory.reserve` answer `{ "error": { "code": "OUT_OF_STOCK" } }`. The step expects no call to `pricing.quote`, because the original code never priced that order.

Two problems do not stop staging, and are listed in `diagnostics`:

- a listed port has no recorded answer in a case, such as a case captured from a real database → `call-not-recorded`, and `pdd lint` may ask for the answer
- the original code makes a call that no prompt of the batch lists, although one lists others → `call-not-listed`

## Local comparison records

**What a case saw beyond its starting stock and outcome goes in a local comparison record beside its test, never in the test.** For test `<test path>`, the [LocalComparison](../../contracts/lint-and-prove.md#localcomparison) record is `.pdd/local-comparison/<test path>`, such as `.pdd/local-comparison/tests/runtime/checkout.buy-two-of-one.json`. A later step (#4268) reads it during discovery. Its keys, in this order:

| Key | Value |
|---|---|
| `schema` | `pdd.local-comparison.v1` |
| `test_path` | the test's path |
| `case_id` | the case |
| `resources` | the case's `resources`: the starting state |
| `final_resources` | the case's `final_resources`, left out when the case has none |
| `steps` | per step in order: `step_id`, then `effects`, `trace` and `calls` when the step has them |

Every test gets a record, even one with no resources. `.pdd/local-comparison/.gitignore` holds `*`, so the records stay out of Git and out of `pdd lint`'s file list, even in a project with no `.pdd/.gitignore`. The manifest lists them under `local_comparisons`, each with its `sha256`.

## Approved tests

**An approved test that disagrees with a frozen case is never overruled.** PDD reads every approved scenario in `test/runtime/`, `tests/runtime/` and `tests/`, resolving named inputs and shared `$seed` worlds from the repository. For a step with the same target prompt, operation, input, earlier steps and starting world as a case step, it checks each of the step's checks against the captured outcome:

- target `result` at any JSON pointer, such as `/total`, inside JSON text, such as `/body#json:/total`, or the whole result at `""`
- target `error` at `/code`
- operators `equals`, `not_equals`, `one_of`, `exists`, `at_least`, `at_most`, `lt` and `gt`, or their other names such as `=` and `lte`

A check on a result when the case failed, or on an error when it returned, disagrees. An approved test with recorded answers for the batch's ports is compared only with a case that gives the same answers. Other targets, such as `world` or `calls`, and other operators are not compared, because the case did not capture them. A disagreement blocks the batch with `expectation-conflict` before any provider call. The diagnostic's `evidence` lists the approved check (`target`, `path`, `op`, `value`) and what the case saw at that place.

For example: an approved test says `checkout` of two single lines has `/total` `17`, and the frozen case says `{"total": 14}`. The batch is blocked, listing `existing-test /total 17` and `case /total 14`.

**An approved test that cannot be compared also stops spending.** If an approved test names a target prompt but cannot be expanded, such as a `$seed` world file that is missing, or a step for a batch operation takes its input or world from something only known while it runs, such as `{"$step": ...}`, the batch is blocked with `unresolved-approved-test` before any provider call. The same happens when an approved test has a case's input, expects an answer that no such case gives, and states its starting world in a way PDD cannot compare, such as `{"stock": {"tea": 3}}`.

## Staging

**Staged files go under `.pdd/migrate/staged/<batch>/`, at their target paths, with a `manifest.json`.** That folder is outside Client JIT discovery, watcher uploads and the prompt tree. `.pdd/migrate/.gitignore` holds `*`, so drafts stay out of `git status` and out of the project's own `pdd lint`, even in a project with no `.pdd/.gitignore`.

**Every draft has its own revision folder, and no revision is deleted.** PDD writes each new draft to `.pdd/migrate/revisions/<batch>/<id>/`. To switch, it moves the current staged folder to its own revision folder, then checks it against the manifest it read before the provider call: the same manifest, and every staged file and record still matching its `sha256`. Only then does the draft become `.pdd/migrate/staged/<batch>/`. The result's `previous_dir` names where the earlier staged folder went.

If a person edited a staged file, or added one, while the provider ran, PDD puts the staged folder back as it was, keeps the draft in its revision folder, and returns `blocked` with `staged-edited`. If the staged folder changed in another way, such as another run staging it, the code is `stage-changed`. Either diagnostic has `draft_dir`, the new draft's folder, so the person can compare the two.

Targets are `prompts/` plus the module path without its extension and without a leading `src/`. The Story is `user_stories/<slug>.md`. If a target prompt, Story or test already exists in the repository, the batch is refused with `target-exists`.

The manifest records the plan ID, batch key, `inventory_id`, a `request_key`, the pinned source files, the contract digests, each staged file's and local comparison record's `sha256`, and per operation its test paths, cases and held-out cases. `stagedSources` returns only the staged prompt, Story and tests, not the records.

A cycle is staged together or not at all.

A retry with the same plan, batch key and `inventory_id` returns `reused` with 0 provider calls. If a person edited a staged file or added one, PDD refuses with `staged-edited` and leaves it in place.

Before the provider call and again before staging, PDD checks that every file of the batch, of the contracts it calls, and of the cases' `sources` still matches its `sha256`. If not, it refuses with `source-changed`. So an edit during generation stages nothing, and the cases must be captured again.

It also says no when:

- the plan is not `pdd.migration-plan.v1` → `plan-invalid`
- the batch is not in the plan → `unknown-batch`
- the plan marks the batch blocked → `batch-blocked`
- a target exists, or two modules share one → `target-exists`, `target-collision`
- a staged file was edited, before or during generation → `staged-edited`
- the staged folder changed during generation → `stage-changed`
- an approved test disagrees with a case → `expectation-conflict`
- an approved test cannot be compared → `unresolved-approved-test`
- the reply leaves out a module → `incomplete-cycle`, `incomplete-batch`
- the reply is malformed → `reply-invalid`
- the provider keeps failing → `provider-failed`
- the signal aborts → `cancelled`
