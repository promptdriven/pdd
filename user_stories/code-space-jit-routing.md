# Keep playing while a prompt changes

As a CLI developer trying hanoi, I want to see which turns use my code so that I can trust my test results after an edit.

## Acceptance criteria

1. **warm-path** With every unit ready, `pdd .`, a prompt or Story, `--cli --shell`, `--serve`, `--call`, `--page` and `pdd mcp` run locally without waiting for a server. Ten warm hanoi turns cost 0 AI calls.
2. **mixed-world** A pure local move, a stale hosted turn, a local database write through `pdd.door.v2` and a prompt-only hosted read share one board. Reject an old revision and never replay or switch routes after an uncertain write.
3. **edit-guard** Editing owned code alone invalidates proof and queues reverse sync. I can try it locally as "unverified" in development. Stop on conflicting edits, missing evidence, a failed contract or an unsupported route. Leave manual edits intact.
4. **honest-tests** `pdd test` names "local code" or "Interpreter". Local success never proves a prompt. CI rejects stale code. Either `--no-jit` or `--interpreter-only` forces the Interpreter without builds, as does an interpret-only prompt.
5. **workspace-trust** A clone with committed records stays on the Interpreter until I approve its commands. Ask again when commands change. Local Try hides SECRET_TEST_KEY unless I allow it in `pdd.json`.
6. **shared-build** Wait for frequent use unless I request compilation. Ten agents share one verified build. Publish new files, hold existing file changes for approval and update stale code incrementally. Discard a broken build and remember the failure.
