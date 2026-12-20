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
- When it says no: nothing is staged and approved files stay as they are. A problem with the plan, the cases or the targets is found before any provider call. The result has `status` `blocked` or `cancelled` and named diagnostics.

![Inputs, outputs and dependencies of cli/migration-batch](../../.pdd/cards/cli/migration-batch.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `generatePromptBatch` | `{ root, plan: MigrationPlan, batch, cases: CaseInventory, provider, signal?, limits? }` | `{ schema: "pdd.migration-batch.v1", status, ok, plan_id, batch, inventory_id, stage_dir, staged, operations, diagnostics, provider_calls }` | — | `provider.generate`, `fs.read`, `fs.write` |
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

</details>

## Moving checkout with Mina

Mina has a plan whose batch `batch:src/checkout.js` holds `src/checkout.js`. It calls `pricing.js#quote` and `inventory.js#reserve` as code. Her frozen cases say: with three teas, buying two at $7 gives `{"total": 14}`, reads once and writes once. With one tea, the same order fails with `OUT_OF_STOCK` and writes nothing. A third case, two lines of one tea each, is a held-out challenge.

The provider gets the checkout code, its exports and the contracts it calls. It writes the prompt and a Story title and role line. PDD writes the Story's criteria and one test per case from the frozen cases. The result is `staged`, with `prompts/checkout.prompt.md`, `user_stories/checkout.md` and three tests, such as `tests/runtime/checkout.buy-two-of-one.json`, under `.pdd/migrate/staged/src-checkout.js/`. `src/` and the repository's `prompts/` are unchanged.

## Frozen cases come first

**Without a frozen case inventory that covers the batch, nothing is generated and no provider is called.** The cases come from the capture of the original code (#4262). Each case has its starting state, the resources it ran with, its steps, and for each step a whole outcome: a returned result, or a domain error code.

It says no, before any provider call, when:

- no cases are given → `cases-required`
- the record is not a `pdd.case-inventory.v1`, its `inventory_id` does not match its content, or a case or step is malformed → `cases-invalid`
- the cases were frozen for another plan, batch or batch key → `cases-stale`
- a case ran fewer than 2 times from a clean state → `unconfirmed-case`
- a case that uses a resource has a step with no observed reads and writes → `missing-effect-observation`
- an operation of the batch has no case → `missing-case`
- an operation has cases from only one starting state and input → `thin-coverage`
- the batch has no held-out challenge case → `missing-challenge`

A step with only a partial check, such as `/total` alone, is malformed. A partial check cannot tell a right prompt from a wrong one.

For example: a suite whose only cases are two empty carts from the same seed gives `thin-coverage`, because nothing in it buys anything.

## What the provider sees

**The provider never sees a case, a test file or an expected value.** Its request holds the batch's module code, exports, domain errors and effects, the target prompt paths, and the names and exports of the contracts the batch calls. Held-out cases stay held out because no case is ever sent.

The provider returns, for every module in the batch, `prompt`, `story.title` and `story.role`. A reply that carries `cases`, `expected`, `expected_error` or `checks` is invalid.

PDD retries an invalid reply or a provider error up to `max_attempts` times. It does not retry a reply that leaves out a module.

## Tests and Story criteria

Each case becomes one scenario file, `<slug>.<case_id>.json`, in `test/runtime/` if it exists, else `tests/runtime/`. Its criterion is the case's `summary`, its starting world is the case's `initial_world`, and each step gets one `equals` check: the whole result, or the error code at `/code`. A step's observed `effects` stay on the step.

The Story lists every case of the module as a numbered criterion, `**<case_id>** <summary>`, in inventory order. Held-out cases are in the tests and the Story. They are only kept from the provider.

**An approved test that disagrees with a frozen case is never overruled.** When an approved scenario step for the same target prompt, operation and input has a whole outcome that differs, the batch is blocked with `expectation-conflict` before any provider call. The diagnostic lists both sources and their values.

For example: an approved test says `quote` of no lines is `1`, and the frozen case says `0`. The batch is blocked, listing `existing-test 1` and `case 0`.

## Staging

**Staged files go under `.pdd/migrate/staged/<batch>/`, at their target paths, with a `manifest.json`.** That folder is outside Client JIT discovery, watcher uploads and the prompt tree. PDD writes into a fresh folder and swaps it in only at the end, so a failure leaves the earlier staged set as it was.

Targets are `prompts/` plus the module path without its extension and without a leading `src/`. The Story is `user_stories/<slug>.md`. If a target prompt, Story or test already exists in the repository, the batch is refused with `target-exists`.

The manifest records the plan ID, batch key, `inventory_id`, a `request_key`, the pinned source files, the contract digests, each staged file's `sha256`, and per operation its test paths, cases and held-out cases.

A cycle is staged together or not at all.

A retry with the same plan, batch key and `inventory_id` returns `reused` with 0 provider calls. If a person edited a staged file, PDD refuses with `staged-edited` and leaves the edit in place.

Before the provider call and again before staging, PDD checks that every file of the batch, of the contracts it calls, and of the cases' `sources` still matches its `sha256`. If not, it refuses with `source-changed`. So an edit during generation stages nothing, and the cases must be captured again.

It also says no when:

- the plan is not `pdd.migration-plan.v1` → `plan-invalid`
- the batch is not in the plan → `unknown-batch`
- the plan marks the batch blocked → `batch-blocked`
- a target exists, or two modules share one → `target-exists`, `target-collision`
- a staged file was edited → `staged-edited`
- the reply leaves out a module → `incomplete-cycle`, `incomplete-batch`
- the reply is malformed → `reply-invalid`
- the provider keeps failing → `provider-failed`
- the signal aborts → `cancelled`
