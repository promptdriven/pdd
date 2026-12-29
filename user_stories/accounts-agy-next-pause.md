# Rotate, pause, and unpause Antigravity seats

As a developer with multiple Antigravity (`agy`) seats in PDD Cloud, I want `pdd accounts next`, `pause`, and `unpause` to support `--provider agy` just like Codex and Claude, so that I can steer all three providers with the same commands.

## Acceptance criteria

1. **next-agy-rotates** With `agy-1` saved as the active Antigravity seat, `pdd accounts next --provider agy` skips `agy-1`, leases `agy-2`, updates the saved active `agy` seat to `agy-2` without local materialization, clears the shared `agy` lease cache, prints `Switched agy account to "agy-2"`, and exits with code 0.
2. **pause-agy-clears-active** `pdd accounts pause agy-2 --provider agy` pauses `agy-2` in PDD Cloud, clears the saved active `agy` seat, clears the shared `agy` lease cache, prints `Paused account "agy-2".`, and exits with code 0.
3. **unpause-agy-resumes** `pdd accounts unpause agy-2 --provider agy` unpauses `agy-2` in PDD Cloud, clears the shared `agy` lease cache, prints `Unpaused account "agy-2".`, and exits with code 0.
4. **invalid-provider-refused** `pdd accounts next --provider gemini` exits with code 2 and makes zero Cloud or cache calls.

## Rules to check

- Rotating, pausing, or unpausing an Antigravity seat never mutates unrelated providers in `accounts-state.json`.

```pdd-boundary
prompts/cli/accounts-cli.prompt.md
```
