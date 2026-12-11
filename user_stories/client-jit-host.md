# Run repeat tests on my machine with Client JIT

As a developer who tests the same prompt many times a day, I want `pdd test --jit` to turn an approved prompt operation into a validated local artifact, so that repeat runs execute on my machine with 0 hosted AI calls.

## Acceptance criteria

1. After a hosted Prompt Interpreter run of `prompts/increment.prompt.md` sends a compile hint, `pdd jit status` shows 1 validated artifact and the run took 1 hosted AI call.
2. A later `pdd test --jit` run with the new input `{"value": 4}` and expected result 5 passes on my machine, its step reports `local-jit`, and the Prompt Interpreter gets 0 new calls.
3. An artifact that returns 2 for every input fails the approved input `{"value": 41}` (expected 42), is rejected, and nothing is stored.
4. After I edit `contracts/increment.md`, the old artifact is refused with `artifact-mismatch`, and the next run falls back to the Prompt Interpreter and stores 1 new artifact.
5. An artifact that loops forever stops at its 500 ms deadline with status `unknown`, never `returned`.
6. After pdd restarts, the next `pdd test --jit` run with the input `{"value": 7}` runs locally with 0 new generations.
7. With a hosted server set, `pdd test --jit` runs the first 2 passes on the Prompt Interpreter, compiles 1 local artifact after the third pass's hint, and runs the fourth pass and a new Story input on my machine (`local-jit`, 0 hosted calls, 0 new AI generations). After I edit `contracts/increment.md`, it falls back to the Prompt Interpreter and passes.
8. `pdd test --jit --offline` makes 0 network calls, and the sign-in token never appears in output or in the environment of the local agent.

## What must not change

- A `pdd test` run without `--jit`, against an older server, or with `--interpreter-only` uses the ordinary Prompt Interpreter path.
- The Prompt Interpreter verdict stays the same with and without Client JIT.

## Rules to check

- The generator never sees approved vectors, expected values, or Story checks. Forbidden: a generator input that carries an expected value.
- A timeout or a lost host reply never reports `returned`. Forbidden: a local artifact result without a confirmed outcome.
