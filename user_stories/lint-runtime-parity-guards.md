# Catch mocked port Takes argument-key mismatches and strip local lint suppressions offline

As a developer authoring Story scenarios with `fixture.lookup` port mocks and local `lint_suppress` metadata, I want offline `pdd lint` to reject undeclared top-level `cases[].args` keys against the unique owning prompt's declared `Takes` schema while keeping heuristic runtime-parity guards (`self-bound-port-prompt`, `port-prompt-recursion-cycle`, `unbacked-world-mutation`, `unbacked-world-seed`, `undeclared-html-selector`, `undeclared-screen-action`, `mocked-port-owner-shadow`, `mocked-port-return-shape`) non-blocking (`preview` / `off`), exempting thin wrappers and shadowed ports, and stripping local `lint_suppress` before compilation and hosted upload.

## Acceptance criteria

1. **reject-unknown-takes-arg-key** A `fixture.lookup` mock for a uniquely owned `<part>.<op>` whose `cases[].args` includes a renamed or misspelled top-level key not in the owner's `Takes` keys emits one `mocked-port-owner-mismatch` (`error`) per port naming the unknown key and owning prompt.
2. **reject-step-override-takes-mismatch** A step-level `simulation_overrides` `fixture.lookup` mock whose `cases[].args` contains an undeclared top-level key emits `mocked-port-owner-mismatch` (`error`).
3. **allow-valid-subset-and-empty-args** A `fixture.lookup` mock whose `cases[].args` uses declared required or optional `Takes` keys, a partial subset of declared keys, or an empty `{}` object passes with `0` findings.
4. **skip-ambiguous-native-and-untyped-owners** Mocks targeting built-in prefixes, `native_only` prompts, thin-wrapper or linked-wrapper prompts declaring or calling their external port, shadowed ports, ambiguous multi-owner operations (`2+` matching prompts), empty `takes_keys`, or scenarios suppressing `mocked-port-owner-mismatch` emit `0` `mocked-port-owner-mismatch` findings.
5. **strip-local-lint-suppress-from-compiled-scenario** Compiling a Short JSON or v1 scenario containing top-level `"lint_suppress"` (or `"pdd_lint_suppress"`) succeeds with `refusal: null` and strips the local metadata key from the compiled `ScenarioSpec` so it never leaks to hosted uploads.

## Rules to check

- Partial subsets of declared `Takes` keys, empty `{}` args, nested object keys, thin wrappers declaring/calling external ports, `native_only` owners, ambiguous multi-owner operations, built-in prefixes, and prose/untyped `Takes` cells must never produce false positives.
- `lint_suppress` and `pdd_lint_suppress` must never appear in compiled or hosted scenario JSON.
- Heuristic parity guards must never default to `error` or fail `--fail-on-warning`; disabling or suppressing `mocked-port-owner-mismatch` also suppresses `mocked-port-owner-shadow` and `mocked-port-return-shape` unless a split rule is explicitly configured in `pdd.json`.
