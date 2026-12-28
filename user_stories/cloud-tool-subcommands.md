# Launch coding tools with a Cloud account

As a developer with PDD Cloud access, I want to prefix my usual coding tool command with `pdd`, so that I can use a team account with my usual tool arguments.

## Acceptance criteria

1. `pdd help codex`, `pdd help claude`, and `pdd help agy` open help for the named tool wrapper.
2. `pdd codex exec`, `pdd claude`, and `pdd agy` pass tool arguments in order, including help, version, and literal `--`, and return the tool's exit code.
3. The tool launchers use a leading `--account team` or `--account=team` to select the team account. A leading `--pdd-help` shows wrapper help without launching the tool. These flags pass to the tool after the first tool argument or `--`.
4. Existing `pdd-codex`, `pdd-claude` and `pdd-agy` scripts still work, while retired `pdd accounts codex`, `pdd accounts sync`, and `pdd accounts auto` refuse cleanly with replacement hints pointing to `pdd codex`, `pdd accounts`, and `pdd uninstall`.

## Rules to check

- Root `pdd --help` lists `pdd codex`, `pdd claude`, and `pdd agy`.

```pdd-boundary
prompts/cli/argument-parser.prompt.md
prompts/cli/command-catalog.prompt.md
```
