# Catch mocked port Takes argument-key mismatches offline

As a developer authoring Story scenarios with `fixture.lookup` port mocks, I want offline `pdd lint` to reject undeclared top-level `cases[].args` keys against the unique owning prompt's declared `Takes` schema, so that renamed or misspelled port argument keys fail locally instead of passing lint as false greens.

## Acceptance criteria

1. **reject-unknown-takes-arg-key** A `fixture.lookup` mock for a uniquely owned `<part>.<op>` whose `cases[].args` includes a renamed or misspelled top-level key not in the owner's `Takes` keys emits one `mocked-port-owner-mismatch` (`error`) per port naming the unknown key and owning prompt.
2. **reject-step-override-takes-mismatch** A step-level `simulation_overrides` `fixture.lookup` mock whose `cases[].args` contains an undeclared top-level key emits `mocked-port-owner-mismatch` (`error`).
3. **allow-valid-subset-and-empty-args** A `fixture.lookup` mock whose `cases[].args` uses declared required or optional `Takes` keys, a partial subset of declared keys, or an empty `{}` object passes with `0` findings.
4. **skip-ambiguous-native-and-untyped-owners** Mocks targeting built-in prefixes, `native_only` prompts, ambiguous multi-owner operations (`2+` matching prompts), empty `takes_keys`, or scenarios suppressing `mocked-port-owner-mismatch` pass with `0` findings.

## Rules to check

- Partial subsets of declared `Takes` keys, empty `{}` args, nested object keys, `native_only` owners, ambiguous multi-owner operations, built-in prefixes, and prose/untyped `Takes` cells must never produce false positives.
