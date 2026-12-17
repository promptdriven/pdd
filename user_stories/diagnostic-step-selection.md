# Run a diagnostic step subset with pdd test --step

As an author iterating on one failing step in a multi-step scenario, I want `pdd test --step <STEP_ID>` to parse repeatable step selectors, advertise `--step` in help, and reject incompatible modes before starting a hosted check, so that I can isolate steps without editing my scenario file on disk.

## Acceptance criteria

1. **parse-single-step** `pdd test --step s1 tests/orders.json --max-calls 5` parses cleanly on the `test` route with `options["--step"]` equal to `["s1"]`, `options["--max-calls"]` equal to `"5"`, and `operands` equal to `["tests/orders.json"]`.
2. **parse-repeated-step** `pdd test orders --step s1 --step s2 --json` collects repeated `--step` values in order as `["s1", "s2"]` alongside `--json`.
3. **reject-blank-step** `pdd test orders --step ""` is rejected by `parseArgv` with `command_input_error` (exit 2).
4. **help-shows-step** `pdd test --help` and `pdd test --help --all` document `--step` as a diagnostic subset option (not a full Story pass) with exit 0 and empty stderr.
5. **reject-incompatible-modes** `pdd test orders --step s1 --lf`, `pdd test orders --step s1 --target code`, `pdd test orders --step s1 --read`, `pdd test --step s1` (missing target), and `pdd test orders other --step s1` (multiple targets) exit with code 2, empty stdout, and a guidance line on stderr before touching the network.

## What must not change

- Existing `pdd test` whole-Story runs, `--target code`, `--target both`, `--affected`, `--read`, `--retry`, and `--lf` keep their existing flags and exit codes.
- Diagnostic `--step` runs never write `.pdd/cache/test/` Story passes or `.pdd/records/` verification evidence.

## Rules to check

- Invalid `--step` mixes fail closed with exit 2 and zero external port calls.
- Native CLI tests verify end-to-end `--step` forwarding to `@promptdriven/runtime-client`, preserved `--max-calls`, non-certifying diagnostic output, and zero cache or `.pdd/records/` writes.
