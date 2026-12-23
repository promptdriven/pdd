# Catch missing fixture call numbers before upload

As a Story author, I want to catch an incomplete clock fixture locally so that a second clock read cannot unexpectedly exhaust my answers.

## Acceptance criteria

1. **single-case** When I compile a clock fixture with a counter and one unnumbered answer, I see `invalid-simulation-binding` at `cases[0].call_index` and advice to add `call_index` or remove `world_pointer`.
2. **partial-list** If only the first of two answers has a number, compilation identifies `cases[1].call_index` and leaves my document unchanged.
3. **explicit-calls** Answers numbered `2` then `1` keep those numbers in that order.
4. **repeatable** Without a counter, my unnumbered answer stays repeatable.
5. **step-override** An unnumbered answer in an indexed override in a canonical scenario identifies the missing field in that step.

## What must not change

- Affected checks and their file previews report the same missing field for a selected scenario. An unchanged, unrelated fixture cannot block the selection.
- Client JIT and single-Story last-failure checks identify the same missing field before execution.
