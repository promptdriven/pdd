---
kind: native-only
reason: Running the current code in child processes, atomic folder swaps and abort signals need verification against real processes and files.
---

# Migration batch

Turns one batch of a migration plan into a staged candidate: a prompt, a Story and a `prompt-runtime.program-scenario.v1` test for each module. Expected values come only from evidence, never from the model that writes the prompt.

A model that writes both the prompt and its expected results can agree with itself and still be wrong. So the provider writes prose and picks inputs, and PDD fills in the expected values from reviewed examples, approved tests, or by running the current code. Staging outside the active tree keeps the running code and approved files safe while a person reviews the candidate.

**In short**
- Starts when a host calls `generatePromptBatch` with a [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan) and a batch ID. There is no CLI command yet.
- Limits: 2 provider attempts, 6 cases per module, and 5,000 ms and 256 KiB for each run of the current code, by default.
- When it says no: nothing is staged, and approved files stay as they are. The result has `status` `blocked` or `cancelled` and named diagnostics.

![Inputs, outputs and dependencies of cli/migration-batch](../../.pdd/cards/cli/migration-batch.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `generatePromptBatch` | `{ root, plan: MigrationPlan, batch, provider, examples?, signal?, limits? }` | `{ schema: "pdd.migration-batch.v1", status, ok, plan_id, batch, stage_dir, staged, operations, diagnostics, provider_calls }` | — | `provider.generate`, `node.exec`, `fs.write` |
| `runImplementation` | `{ root, file, name, args, domainErrors, limits }` | `{ ok, outcome?, reason? }` | — | `node.exec` |
| `stagedSources` | `{ root, stage_dir }` | `{ path, bytes }[]` | — | `fs.read` |

## External ports

- `provider.generate`
- `node.exec`
- `fs.read`
- `fs.write`

## Dependencies

- [Migration plan](migration-plan.prompt.md)
- [Client JIT host](client-jit-host.prompt.md)
- [MigrationPlan](../../contracts/lint-and-prove.md#migrationplan)

</details>

## Moving checkout with Mina

Mina has a plan whose batch `batch:src/checkout.js` holds `src/checkout.js`. It calls `pricing.js#quote` and `inventory.js#reserve` as code. She gives two reviewed examples: 2 teas at $3 give `{"total": 6}`, and a sold-out item gives the error `OUT_OF_STOCK`.

The provider gets the checkout code, its exports and the contracts it calls. It writes the prompt, a Story title and role line, and two cases with inputs and summaries. PDD matches each input to an example and writes the checks. The result is `staged`, with `prompts/checkout.prompt.md`, `user_stories/checkout.md` and `tests/runtime/checkout.json` under `.pdd/migrate/staged/src-checkout.js/`. Client JIT discovery on those files gives two vectors: one whole result and one domain error. `src/` and the repository's `prompts/` are unchanged.

## What the provider sees

**The provider never sees a test file, a check or an expected value.** Its request holds the batch's module code, exports, domain errors and effects, the target prompt paths, and the names and exports of the contracts the batch calls.

The provider returns, for every module in the batch, `prompt`, `story.title`, `story.role`, and 1 to `max_cases` cases. Each case has a kebab-case `name`, an exported `operation`, a literal object `input` and a `summary`. A case that carries `expected`, `expected_error` or `checks` makes the reply invalid.

PDD retries an invalid reply or a provider error up to `max_attempts` times. It does not retry a reply that leaves out a module.

## Where expected values come from

For each case, PDD looks for evidence with the same module, operation and input:

| Source | `source` | When |
|---|---|---|
| A reviewed example passed in `examples` | `example` | always |
| A step of an approved scenario in `test/runtime/`, `tests/runtime/` or `tests/` for the target prompt | `existing-test` | always |
| A run of the current code | `implementation` | when the function's parameters are plain names and the input's keys are among them |

The current code runs in a child Node process with a time limit and a minimal environment. Each input key fills the parameter with that name. A return value that is JSON becomes the whole expected result. A thrown message listed in the domain errors of the module or the contracts it calls becomes the expected error code. Anything else, such as a database error, is not evidence.

**PDD never makes up an expected value.** A case with no evidence is dropped with `missing-evidence`. When complete sources disagree, the batch is blocked with `expectation-conflict`, and the diagnostic lists each source and its value.

A whole result or an error code becomes one `equals` check, which Client JIT turns into a vector. An example with only partial `checks` is kept for scenario replay. An operation with no complete case gives `missing-complete-outcome`, and its `validatable` is `false`.

For example: the current `quote` returns `0` for no lines, but an example says `1`. The batch is blocked with `expectation-conflict`, listing `example 1` and `implementation 0`.

## Staging

**Staged files go under `.pdd/migrate/staged/<batch>/`, at their target paths, with a `manifest.json`.** That folder is outside Client JIT discovery, watcher uploads and the prompt tree. PDD writes into a fresh folder and swaps it in only at the end, so a failure leaves the earlier staged set as it was.

Targets are `prompts/` plus the module path without its extension and without a leading `src/`. The Story is `user_stories/<slug>.md`. The test is `<slug>.json` in `test/runtime/` if it exists, else `tests/runtime/`. If a target prompt or Story already exists in the repository, the batch is refused with `target-exists`.

The manifest records the plan ID, batch key, a `request_key`, the pinned source files, the contract digests, each staged file's `sha256`, and per operation its evidence.

A cycle is staged together or not at all.

A retry with the same `request_key` returns `reused` with 0 provider calls. If a person edited a staged file, PDD refuses with `staged-edited` and leaves the edit in place.

Before the provider call and again before staging, PDD checks that every file of the batch and of the contracts it calls still matches the plan's `sha256`. If not, it refuses with `source-changed`.

It says no when:

- the plan is not `pdd.migration-plan.v1` → `plan-invalid`
- the batch is not in the plan → `unknown-batch`
- the plan marks the batch blocked → `batch-blocked`
- a source file changed since the plan → `source-changed`
- a target exists, or two modules share one → `target-exists`, `target-collision`
- a staged file was edited → `staged-edited`
- the reply leaves out a module → `incomplete-cycle`, `incomplete-batch`
- the reply is malformed → `reply-invalid`
- the provider keeps failing → `provider-failed`
- the signal aborts → `cancelled`
- evidence disagrees → `expectation-conflict`
- a module has no case with evidence → `no-cases`
