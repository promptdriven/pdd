# Catch screen action, port-owner, and recursion defects offline

As a developer authoring prompts and Story scenarios, I want offline `pdd lint` to catch invalid screen `handle_event` actions, mocked port-owner mismatches, and static `port.prompt` recursion cycles before running `pdd test`, so that broken scenarios fail locally in milliseconds without false greens.

## Acceptance criteria

1. **reject-invalid-frame-action** A `handle_event` step (inheriting top-level `entry_path` or setting its own) targeting an undeclared button ID or an undocumented event kind emits `invalid-frame-action` (`error`), while a parameterized control ID and a `key` event on `board` pass with `0` findings.
2. **allow-documented-adapter-event** A `handle_event` step using a custom event kind explicitly backticked under the screen prompt's `## External ports` or `## Controls` passes with `0` findings.
3. **reject-shadowed-port-owner** A prompt or scenario mocking `<part>.<stem>` when a checkable prompt under `prompts/<part>/` has filename `<stem>.prompt.md` and exposes different operations emits `mocked-port-owner-mismatch` (`error`).
4. **reject-disjoint-mock-shape** A scenario mocking `<part>.<op>` with a result object whose top-level keys are disjoint from `prompts/<part>/*.prompt.md#<op>` emits `mocked-port-owner-mismatch` (`error`), while a compatible mock sharing declared top-level keys passes with `0` findings.
5. **reject-recursion-cycle** A scenario whose declared calls form a direct `port.prompt` self-loop or a two-prompt mutual adapter recursion cycle emits `port-prompt-recursion-cycle` (`error`), while an acyclic cross-prompt call passes with `0` findings.
6. **warn-self-bound-port-prompt** A step entering a prompt operation directly while its effective `simulation` exposes a `port.prompt` targeting that same operation emits `self-bound-port-prompt` (`warn`), while an unrelated step passes with `0` findings.

## Rules to check

- Intra-prompt and peer-only recursion, `key`/`tick` events, `native_only` prompts, parameterized control IDs, documented adapter events, and compatible cross-part mocks must never produce false positives.
