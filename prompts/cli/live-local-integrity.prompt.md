# Local proof integrity and mutation checks

Verifies offline proof hashes against current files and environment digests, and runs weak-Story mutation checks so stale receipts and tautological Stories cannot pass as proved.

A cached proof receipt can silently outlive a changed prompt, Story, fixture, interpreter engine, or OS, and a weak Story can stay green even when a critical rule is deleted from its prompt. Checking proof hashes offline and verifying that removing each prompt rule breaks its owning Story keeps every green proof honest.

**In short**
- Starts during offline proof freshness checks (`pdd test`, `pdd prove`) or when running the weak-Story mutation check (`pdd prove --check-mutations`).
- Limits: zero network, AI, or sandbox calls for hash verification; checks all five required hashes (`prompt`, `story`, `fixtures`, `engine`, `os`) plus any recorded `selection` or `sandbox_policy`.
- When it says no: mismatched hashes mark clauses `Not proved` (exit `3`), surviving prompt-rule mutants fail with `Failed` (exit `1`), and empty rule lists return `empty_rules`.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/live-local-integrity](../../.pdd/cards/cli/live-local-integrity.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `verify_proof_hashes` | `{ recorded?: ProofHashManifest, current: ProofHashManifest, clauses }` | `{ state, stale_fields, affected_clauses, coverage, exit_code }` | — | — |
| `check_story_mutation` | `{ prompt_path: text, story_path: text, rules: MutationRuleOutcome[] }` | [MutationCheckResult](../../contracts/live-local.md#proof-integrity-and-mutation) | `empty_rules` | — |

## Dependencies

- [Project declarations](../../contracts/live-local.md#project-declarations)
- [Proof integrity and mutation](../../contracts/live-local.md#proof-integrity-and-mutation)

</details>

## Sam checks proof freshness and tests a Story for weakness

After upgrading the Prompt Interpreter engine, Sam runs offline proof verification on `sync`. Because the recorded `engine` hash no longer matches the current engine hash, `verify_proof_hashes` marks `sync` stale and `Not proved` with exit `3` without launching any sandbox. Next she runs the weak-Story mutation check on `prompts/billing.prompt.md` against `user_stories/billing.md`. Removing rule `cap-check` makes the Story fail (`killed`), but removing rule `mask-secret` still leaves the Story passing (`surviving`). PDD flags the weak Story with exit `1` and names `mask-secret`.

## Offline proof hashes

### `verify_proof_hashes`

Compares a recorded [ProofHashManifest](../../contracts/live-local.md#proof-integrity-and-mutation) with the current digests completely offline and reports whether live clauses remain current or stale.

**Any change in the prompt, Story, fixtures, engine, or OS digest invalidates the recorded proof offline and marks every live clause `Not proved`.**

- Collect all clause IDs in `clauses` whose `level` is `Live-local`, sorted lexically by clause ID.
- If `recorded` is absent or `null`, return `{ state: "missing", stale_fields: [], affected_clauses: <all live clause IDs>, coverage: <each live clause mapped to "Not proved">, exit_code: 3 }`.
- Compare the five required digest keys in lexical order: `engine`, `fixtures`, `os`, `prompt`, `story`. Also compare `selection` and `sandbox_policy` whenever present in `recorded`. A key is stale if it is missing from either manifest or its recorded value differs from `current`.
- Keep `stale_fields` sorted lexically. For example, if `engine` and `prompt` changed while `fixtures`, `os`, and `story` still match, `stale_fields` is `["engine", "prompt"]`.
- When `stale_fields` is nonempty, return `{ state: "stale", stale_fields, affected_clauses: <all live clause IDs>, coverage: <each live clause mapped to "Not proved">, exit_code: 3 }`.
- When every checked digest matches, return `{ state: "current", stale_fields: [], affected_clauses: [], coverage: <each live clause mapped to "Live-local">, exit_code: 0 }`.

## Weak-Story mutation check

### `check_story_mutation`

Evaluates the observed Story test outcomes produced when each rule is removed one at a time from a prompt, and returns a [MutationCheckResult](../../contracts/live-local.md#proof-integrity-and-mutation).

**Removing a rule from a prompt must make its owning Story fail; any rule whose removal still leaves the Story passing flags a weak Story.**

```mermaid
flowchart TD
  A["Check rule outcomes"] --> B{"Any rule list?"}
  B -- No --> C["Refuse empty list"]
  B -- Yes --> D{"Any mutant passed?"}
  D -- Yes --> E["Flag weak Story"]
  D -- No --> F{"Any rule unevaluated?"}
  F -- Yes --> G["Report Not proved"]
  F -- No --> H["Report strong Story"]
```

- Partition `rules` in input order by `mutant_story_result`:
  - `failed` → mutant killed; append `rule.id` to `killed_rules`.
  - `passed` → mutant survived (Story is weak or tautological); append `rule.id` to `surviving_rules`.
  - `not_proved` → could not evaluate; append `rule.id` to `unevaluated_rules`.
- Apply strict verdict precedence:
  1. If `surviving_rules` is nonempty, return `status: "weak"`, `outcome: "Failed"`, `exit_code: 1`, and `diagnostic: "Weak Story: removing rule(s) <ids joined by ', '> still passed <story_path>."`.
  2. Else if `unevaluated_rules` is nonempty, return `status: "not_proved"`, `outcome: "Not proved"`, `exit_code: 3`, and `diagnostic: "Mutation check incomplete: <ids joined by ', '> not proved."`.
  3. Else return `status: "strong"`, `outcome: "Proved"`, `exit_code: 0`, and `diagnostic: "Mutation check passed: <N>/<N> prompt rules killed by <story_path>."` where `<N>` is the number of rules.
- For example, with 2 rules where `rule-1` has `mutant_story_result: "failed"` and `rule-2` has `mutant_story_result: "passed"` for `user_stories/billing.md`, return `status: "weak"`, `outcome: "Failed"`, `exit_code: 1`, `killed_rules: ["rule-1"]`, `surviving_rules: ["rule-2"]`, `unevaluated_rules: []`, and `diagnostic: "Weak Story: removing rule(s) rule-2 still passed user_stories/billing.md."`.

It says no when:

- `rules` is missing or empty → `empty_rules`
