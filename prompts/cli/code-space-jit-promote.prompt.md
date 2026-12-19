# Code-space JIT promotion

Evaluates runtime promotion hints, plans multi-language target files with ownership headers, admits validated code into ready state, and scores six-stage end-to-end promotion runs.

Promoting a prompt to real code without approval, ownership headers, or passing Story checks can silently spend provider budget or activate broken code that drifts from the prompt.

**In short**
- Starts when a runtime promotion hint arrives, a developer runs `pdd jit promote`, promoted code finishes Story checks, or a six-stage end-to-end check runs.
- Limits: requires hint version `1`, at least `3` qualifying runs, unexpired UTC timestamps, supported boundaries (`cli`, `http`, `mcp`, `port`), and top-of-file ownership headers across JS, Python, Rust, Go, and Swift.
- When it says no: skips stale or unready hints, surfaces a pending message without spending unapproved provider budget, or keeps the unit in `prompt-only` on `hosted-interpreter` with a clear reason and `record: null`.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/code-space-jit-promote](../../.pdd/cards/cli/code-space-jit-promote.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `evaluate_compile_hint` | `{ hint: { version: int, project_id: text, source_digest: text, semantic_digest: text, prompt_path: text, operation: text, expires_at: text, qualifying_runs: int }, live: { project_id: text, source_digest: text, semantic_digest: text, now: text }, already_ready: bool, explicit_promote: bool, auto_promote_opt_in: bool }` | `{ eligible: bool, action: "promote" \| "surface-pending" \| "skip", pending_surface_message: text \| null, reason: text }` | — | — |
| `plan_code_promotion_target` | `{ prompt_path: text, repo_language: "js" \| "python" \| "rust" \| "go" \| "swift", existing_code_path?: text \| null, boundary: "cli" \| "http" \| "mcp" \| "port" }` | `{ ok: bool, code_path: text \| null, owner_header: text \| null, pdd_json_target_key: text \| null, boundary: text \| null, error_code: text \| null }` | `invalid-prompt-path`, `unsupported-boundary` | — |
| `admit_promoted_code` | `{ unit_id: text, prompt_path: text, code_path: text, has_owner_header: bool, prompt_hash: text, dependency_closure_hash: text, code_hash: text, story_hash: text, verified_at: text, target_code_passed: bool, failed_step_id?: text \| null, failed_check_detail?: text \| null, require_parity: bool, parity_passed?: bool \| null, story_uses_partial_checks: bool }` | `{ activated: bool, state: "ready" \| "prompt-only", route: "real-code" \| "hosted-interpreter", refusal_code: text \| null, failure_detail: text \| null, record: { prompt_hash: text, dependency_closure_hash: text, code_hash: text, last_verified_story_hash: text, verified_at: text } \| null }` | `missing-owner-header`, `story-validation-failed`, `parity-mismatch` | — |
| `evaluate_six_stage_e2e` | `{ language: "js" \| "python" \| "rust", stages: { s1_promoted_partial_checks: bool, s2_warm_ai_calls: int, s3_stale_old_code_invoked: bool, s3_sibling_ai_calls: int, s4_drifted_bug_refused: bool, s5_world_consistent: bool, s5_double_executed_on_timeout: bool, s6_repromoted_ai_calls: int } }` | `{ passed: bool, language: text, failed_stages: text[] }` | — | — |

## Dependencies

- [ScenarioSpec](../../contracts/lint-and-prove.md#scenariospec)
- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## From a warm prompt to verified real code

Nora runs her Hanoi solver three times in Prompt Space and receives a version `1` promotion hint for `prompts/hanoi.prompt.md`. Because she has neither run `pdd jit promote` nor opted into auto-promotion, the hint surfaces `Ready to promote: prompts/hanoi.prompt.md -> real code` instead of spending provider budget silently. Nora then runs `pdd jit promote`, which plans `src/hanoi.mjs` with `// Prompt: prompts/hanoi.prompt.md` registered under `prompts/hanoi.prompt.md` on the `cli` boundary. Her promoted code passes every Story check — including partial `/stdout` checks — and matches the hosted interpreter, so it activates as `ready` on `real-code` with a fresh `.pdd/code-jit.json` record. **Only approved, owned, and Story-verified code ever activates on `real-code`.**

## Evaluating promotion hints and target plans

### `evaluate_compile_hint`

A caller passes a runtime promotion hint, live prompt metadata, whether the unit is already ready, and the caller's approval flags to decide whether to promote, surface a pending notice, or skip. **Eligible hints never spend provider budget without explicit `pdd jit promote` or `auto_promote_opt_in: true`.**

```mermaid
flowchart TD
  A["Promotion hint arrives"] --> B{"Hint matches live prompt?"}
  B -- No --> N1["Skip hint"]
  B -- Yes --> C{"Unexpired with enough runs?"}
  C -- No --> N1
  C -- Yes --> D{"Unit already ready?"}
  D -- Yes --> N1
  D -- No --> E{"Explicit or opt-in approval?"}
  E -- Yes --> P["Promote to real code"]
  E -- No --> S["Surface pending message"]
```

Check these rules in strict order from top to bottom and return the first match:

| # | Condition | `eligible` | `action` | `pending_surface_message` | `reason` |
|---|---|---|---|---|---|
| 1 | `hint.version` is not `1` | `false` | `skip` | `null` | `unsupported-hint-version` |
| 2 | `hint.project_id` differs from `live.project_id` | `false` | `skip` | `null` | `project-mismatch` |
| 3 | `hint.source_digest` differs from `live.source_digest`, or `hint.semantic_digest` differs from `live.semantic_digest` | `false` | `skip` | `null` | `stale-hint` |
| 4 | `live.now` is greater than or equal to `hint.expires_at` in ISO-8601 UTC order | `false` | `skip` | `null` | `hint-expired` |
| 5 | `hint.qualifying_runs` is less than `3` | `false` | `skip` | `null` | `insufficient-runs` |
| 6 | `already_ready` is `true` | `false` | `skip` | `null` | `already-ready` |
| 7 | `explicit_promote` is `true`, or `auto_promote_opt_in` is `true` | `true` | `promote` | `Ready to promote: <hint.prompt_path> -> real code` | `eligible` |
| 8 | Otherwise (`explicit_promote` is `false` and `auto_promote_opt_in` is `false`) | `true` | `surface-pending` | `Ready to promote: <hint.prompt_path> -> real code` | `approval-required` |

Requiring at least `3` qualifying runs avoids promoting one-off drafts, and treating `live.now` equal to `hint.expires_at` as expired ensures stale hints never slip through at the boundary. For example: a hint for `prompts/hanoi.prompt.md` with `qualifying_runs: 3`, matching digests, `expires_at: "2026-12-20T00:00:00Z"`, `live.now: "2026-12-19T12:00:00Z"`, `already_ready: false`, `explicit_promote: false`, and `auto_promote_opt_in: false` returns `eligible: true`, `action: "surface-pending"`, `pending_surface_message: "Ready to promote: prompts/hanoi.prompt.md -> real code"`, and `reason: "approval-required"`.

### `plan_code_promotion_target`

A developer promoting a prompt supplies its path, repository language, optional existing code path, and execution boundary to get the target file path, ownership header, and `pdd.json` target key. **Every planned target gets a safe repo-relative path, a language-appropriate top-of-file ownership header, and `pdd_json_target_key` equal to `prompt_path`.**

When planning says no, it returns `ok: false`, sets `code_path`, `owner_header`, `pdd_json_target_key`, and `boundary` to `null`, and sets `error_code` on the first matching check:

1. `prompt_path` does not end with `.prompt.md`, has an empty stem before `.prompt.md`, contains `..`, contains `\`, or starts with `/` → `invalid-prompt-path`
2. `boundary` is not one of `cli`, `http`, `mcp`, or `port` → `unsupported-boundary`

When both checks pass, return `ok: true`, `error_code: null`, `pdd_json_target_key: prompt_path`, and the validated `boundary`. Derive `<stem>` as the filename of `prompt_path` without its leading directories and without `.prompt.md`. If `existing_code_path` is a non-empty string that contains no `..`, no `\`, and no leading `/`, use `existing_code_path` as `code_path`; otherwise build `src/<stem>.<ext>` using the repository language:

| `repo_language` | Default `code_path` | `owner_header` |
|---|---|---|
| `js` | `src/<stem>.mjs` | `// Prompt: <prompt_path>` |
| `python` | `src/<stem>.py` | `# Prompt: <prompt_path>` |
| `rust` | `src/<stem>.rs` | `// Prompt: <prompt_path>` |
| `go` | `src/<stem>.go` | `// Prompt: <prompt_path>` |
| `swift` | `src/<stem>.swift` | `// Prompt: <prompt_path>` |

For example: `prompts/billing/payments.prompt.md` with `repo_language: "rust"` and `boundary: "mcp"` plans `code_path: "src/payments.rs"`, `owner_header: "// Prompt: prompts/billing/payments.prompt.md"`, and `pdd_json_target_key: "prompts/billing/payments.prompt.md"`.

## Admitting verified code and scoring end-to-end runs

### `admit_promoted_code`

After promoted code is written and tested, the admission gate decides whether to activate it in `ready` state on `real-code` and emit its `.pdd/code-jit.json` freshness record. **Stories that use partial checks (`story_uses_partial_checks: true`) are always accepted as valid proof — admission never rejects a Story for partial assertions.**

Refusals always keep the unit unactivated (`activated: false`, `state: "prompt-only"`, `route: "hosted-interpreter"`, `record: null`) so broken code never replaces the hosted interpreter. Check these rules in strict order from top to bottom and return the first match:

| # | Condition | `refusal_code` | `failure_detail` |
|---|---|---|---|
| 1 | `has_owner_header` is `false` | `missing-owner-header` | `Promoted file must include a top-of-file Prompt ownership header.` |
| 2 | `target_code_passed` is `false` | `story-validation-failed` | `<failed_step_id>: <failed_check_detail>` when both are non-empty strings, otherwise `Story validation failed.` |
| 3 | `require_parity` is `true` and `parity_passed` is not `true` | `parity-mismatch` | `<failed_step_id>: <failed_check_detail>` when both are non-empty strings, otherwise `Interpreter parity check failed.` |

When all three checks pass, return `activated: true`, `state: "ready"`, `route: "real-code"`, `refusal_code: null`, `failure_detail: null`, and `record: { prompt_hash, dependency_closure_hash, code_hash, last_verified_story_hash: story_hash, verified_at }`. For example: a failing Story step `solve-3` with detail `/stdout expected 7 moves, got 5` returns `activated: false`, `state: "prompt-only"`, `route: "hosted-interpreter"`, `refusal_code: "story-validation-failed"`, `failure_detail: "solve-3: /stdout expected 7 moves, got 5"`, and `record: null`.

### `evaluate_six_stage_e2e`

Scores a six-stage end-to-end promotion run for `js`, `python`, or `rust` and lists every violated stage in ascending order. **A multi-language promotion run passes only when every stage from `stage-1` through `stage-6` meets its invariant with zero violations.**

Evaluate all six stages and append each failing stage identifier to `failed_stages` in ascending order:

1. `stage-1` fails when `s1_promoted_partial_checks` is not `true` (promotion must succeed on Stories using partial checks).
2. `stage-2` fails when `s2_warm_ai_calls` is not `0` (warm runs on promoted code must make zero AI calls).
3. `stage-3` fails when `s3_stale_old_code_invoked` is `true` or `s3_sibling_ai_calls` is not `0` (editing a prompt must never execute stale code, and unaffected siblings must stay warm with zero AI calls).
4. `stage-4` fails when `s4_drifted_bug_refused` is not `true` (a drifted or buggy re-promotion must be refused before activation).
5. `stage-5` fails when `s5_world_consistent` is not `true` or `s5_double_executed_on_timeout` is `true` (world state must stay consistent across boundaries with zero double execution on timeout).
6. `stage-6` fails when `s6_repromoted_ai_calls` is not `0` (after re-promotion succeeds, warm runs must return to zero AI calls).

Return `language` unchanged, `failed_stages` as the ordered list (`[]` when clean), and `passed: true` only when `failed_stages` is empty. For example: a `rust` run with `s2_warm_ai_calls: 1`, `s3_stale_old_code_invoked: true`, and `s5_double_executed_on_timeout: true` returns `passed: false`, `language: "rust"`, and `failed_stages: ["stage-2", "stage-3", "stage-5"]`.
