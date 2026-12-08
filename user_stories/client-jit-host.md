# Run repeat Checks on my machine with Client JIT

As a developer who checks the same prompt many times a day, I want pdd to turn an approved prompt operation into a validated local artifact, so that later Checks run on my machine with 0 hosted AI calls.

## Acceptance criteria

1. After a hosted Check of `prompts/increment.prompt.md` sends a compile hint, the Client JIT status shows 1 validated artifact and the Check took 1 hosted AI call.
2. A later Check with the new input `{"value": 4}` and the expected result 5 passes on my machine, its step reports `local-jit`, and the hosted interpreter gets 0 new calls.
3. An artifact that returns 2 for every input fails the approved input `{"value": 41}` (expected 42), is rejected, and nothing is stored.
4. After I edit `contracts/increment.md`, the old artifact is refused with `artifact-mismatch`, and the next Check goes back to the hosted interpreter and stores 1 new artifact.
5. An artifact that loops forever stops at its 500 ms deadline with status `unknown`, never `returned`.
6. After pdd restarts, the next Check with the input `{"value": 7}` runs locally with 0 new generations.
7. With a hosted server set, `pdd test --jit` runs the first 2 Checks on the hosted interpreter, compiles 1 local artifact after the third Check's hint, and runs the fourth Check and a new Story input on my machine (`local-jit`, 0 hosted calls, 0 new AI generations). After I edit `contracts/increment.md`, it goes back to the hosted server and passes.
8. `pdd test --jit --offline` makes 0 network calls, and the sign-in token never appears in output or in the environment of the local agent.

## What must not change

- A Check without Client JIT opt-in, against an older server or with `--interpreter-only` uses the ordinary hosted path.
- The hosted Check verdict stays the same with and without Client JIT.

## Rules to check

- The generator never sees approved vectors, expected values or Story checks. Forbidden: a generator input that carries an expected value.
- A timeout or a lost host reply never reports `returned`. Forbidden: a local artifact result without a confirmed outcome.
