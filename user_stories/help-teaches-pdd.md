# Learn PDD from pdd help

As a developer learning PDD in the terminal, I want `pdd help` and `pdd help prompting` to show the current workflow, authoring rules, and installed guide paths offline, so that I can author prompts and Stories without network access.

## Acceptance criteria

1. **root-help-workflow** `pdd` (without a `pdd.json` `"entry"`), `pdd --help`, `pdd -h`, and `pdd help` each list the core workflow (`pdd lint`, `pdd draw`, `pdd test`, `pdd <PROMPT.md|STORY|.>`, `pdd prove`, `pdd update`), name `pdd help prompting` and `pdd help all` without dumping raw local install paths in root help, print nothing to stderr, and exit with code 0.
2. **prompting-prompt-section** `pdd help prompting` shows how to write a prompt file, `prompts/NAME.prompt.md`, with its `## Dependencies` section, prints nothing to stderr, and exits with code 0.
3. **prompting-story-section** `pdd help prompting` shows how to write a Story file, `user_stories/STORY.md`, with its `Acceptance criteria`, and the Story's test file, `tests/STORY.json`, gives a matching example using `**done-task**` and `"done-task"`, and exits with code 0.
4. **prompting-workflow-commands** `pdd help prompting` names the current workflow commands `pdd lint`, `pdd lint --ai`, `pdd test`, `pdd <PROMPT.md|STORY|.>`, and `pdd prove`, and exits with code 0.
5. **prompting-skill-paths** `pdd help prompting` names the full paths of the installed `skills/pdd/SKILL.md` and `skills/pdd/references/prompting.md`, and exits with code 0.
6. **prompting-unknown-command** `pdd prompting` is an unknown command: it prints nothing to stdout, prints one line to stderr that says "Unknown command" and names `prompting`, and exits with code 2.

## What must not change

- Root help keeps its heading, concise Quick start, grouped command sections (core commands, `Autopilot`, `Cloud accounts`, `Help`), and a single-line footer pointing to `pdd <command> --help`.
- `pdd help all` and `pdd --help --all` reveal advanced commands (`vector export`, `mcp`, `jobs`, `jit`, `completion`, `-VV`).
- Unknown commands exit with code 2, and `pdd --version` prints only the CLI version.

## Rules to check

- The two paths printed by `pdd help prompting` are absolute paths to existing installed `skills/pdd/SKILL.md` and `skills/pdd/references/prompting.md` files. Forbidden: a relative path, a web link, or a path to a missing file.
- Help is strictly offline and read-only. Forbidden: any sign-in check, network or Prompt Interpreter call, PATH probe, or file write.
- `prompting` is a help topic, not a command. Forbidden: `pdd prompting` executing or printing help, or `pdd help prompting` with an extra word printing the topic instead of exiting with code 2.
- Native CLI tests verify both printed paths are absolute and exist on disk, and replay every scenario vector directly against the compiled `pdd` binary.
