# Stage Prompt-Space delta scenarios without dropping negative probes

As a developer authoring a staged `Through: prompt-pr` wave in a brownfield repository, I want to mark Prompt-Space-only companion scenarios with `"phase": "prompt-pr"` and keep baseline negative probes in the Story union so that native CI can replay baseline scenarios while Prompt Space still verifies every refusal probe.

## Acceptance criteria

1. **phase-prompt-pr** Compiling a Short JSON scenario declaring `"phase": "prompt-pr"` succeeds with `refusal: null` and preserves `"phase": "prompt-pr"` in the local compiled document.
2. **reject-invalid-phase** Compiling a scenario declaring `"phase": "staging"` fails offline with refusal code `invalid-document`.
3. **story-union-coverage** Planning `user_stories/vault.md` across baseline `tests/vault.json` (checking `read-file` and `reject-traversal`) and companion `tests/vault.delta.json` (`"phase": "prompt-pr"` checking `preview-v2`) covers all three criteria in the Story union with zero findings.
4. **retain-negative-probes** Selecting only `tests/vault.delta.json` when sibling `tests/vault.json` holds the `reject-traversal` negative probe surfaces `tests/vault.json` and `reject-traversal` in `dropped_negative_probes`.

## Rules to check

- Selecting a delta companion alone must never hide unselected baseline negative probes. Forbidden: accepting unknown `"phase"` values or silently omitting baseline negative probes from the Story union.
