# Run a hosted check with a read-only home

As a developer in a sandbox, I want to see how to choose a writable state directory so that I can run my Story without changing home permissions.

## Acceptance criteria

1. **blocked-home** With a fresh read-only home, `pdd test` exits 5 before submitting a Check and tells me to set `PDD_STATE_DIR` to a writable directory outside the repository.
2. **writable-override** With that override the same passing Story submits a Check, exits 0 and shows no recovery advice.
3. **other-directory** An unrelated directory creation error retains its own diagnostic without advice about runtime state.
4. **existing-state** If the sandbox blocks permissions or subdirectory creation inside existing runtime state, I get the same recovery advice and exit 5 before submission.
