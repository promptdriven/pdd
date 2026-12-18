# Explain why pdd jit compile returns no-vectors

As a developer compiling a stateful CLI prompt with Client JIT, I want `pdd jit compile` and `pdd jit status` to explain why a passing Story produced `no-vectors` and fail unambiguously when a targeted compile generates nothing, so that I can either add whole-target checks or explicit vector files without guessing.

## Acceptance criteria

1. **partial-checks-explain-missing-whole-targets** Diagnosing stateful `prompts/hanoi.prompt.md#main` (`reads_world: true`, `writes_world: true`) with initial step `board-init` checking only `result` at `"/stdout"` returns `eligible: false`, `vector_source: null`, `diagnostic.code: "missing-whole-result-and-world"`, `step_id: "board-init"`, `missing_targets: ["result", "world"]`, empty-pointer `""` examples for both, and `alternative: "tests/client-jit/*.json"`.
2. **complete-first-step-becomes-eligible** Replacing `board-init` with whole-result (`path: ""`) and whole-world (`path: ""`, `value_is_object: true`) `equals` checks returns `eligible: true`, `vector_source: "stories"`, `usable_vector_count: 1`, and `diagnostic: null`.
3. **later-state-dependent-step-explained** Diagnosing stateful `prompts/hanoi.prompt.md#main` whose only step `reject-illegal` has `first: false` returns `eligible: false`, `diagnostic.code: "state-dependent-step"`, `step_id: "reject-illegal"`, and `alternative: "tests/client-jit/*.json"`.
4. **explicit-vectors-override-story-checks** Supplying `explicit_vector_count: 2` for `prompts/hanoi.prompt.md#main` even with partial Story checks returns `eligible: true`, `vector_source: "vectors"`, `usable_vector_count: 2`, and `diagnostic: null`.
5. **targeted-no-vectors-fails-unambiguously** Evaluating a targeted compile (`targeted: true`) with one `no-vectors` result for `prompts/hanoi.prompt.md#main` returns `ok: false`, `exit_code: 1`, `generator_calls_allowed: 0`, and attaches `reason` and `vector_diagnostic` on `results/0`.
6. **untargeted-workspace-reports-reason-and-skips-generator** Evaluating an untargeted compile (`targeted: false`) with `prompts/calc.prompt.md#add` (`ready`) and `prompts/hanoi.prompt.md#main` (`no-vectors`) returns `ok: true`, `exit_code: 0`, `generator_calls_allowed: 1`, and preserves `reason` and `vector_diagnostic` on the `no-vectors` row.

## What must not change

- Partial field checks remain valid Story tests and never weaken Client JIT whole-result or whole-world validation.
- Operations with `no-vectors` or `ineligible` status allow `0` generator calls, and targeted `pdd jit compile` never returns `ok: true` or exit code `0` when nothing compiled.
