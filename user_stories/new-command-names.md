# Use one name for each command

As a developer using PDD in the terminal, I want `pdd test`, `pdd lint`, `pdd update`, and direct `pdd <PROMPT.md|STORY|.>` execution while retired names (`check`, `try`, `simulate`, `sim`, `workflow`) refuse clearly, so that every command has one obvious form.

## Acceptance criteria

1. `pdd --help` lists `pdd <PROMPT.md|STORY|.>`, `pdd test`, `pdd lint`, and `pdd update`, never says "pdd check", "pdd try", "pdd sim", "pdd simulate", or "Simulator", prints nothing to stderr, and exits with code 0. `pdd update --main` selects the latest commit on main, and `pdd update --help` lists `--main`.
2. `pdd test --help` lists the everyday `pdd test` forms (`pdd test`, `--target code`, `--files`, `--read`, and `--screen`) and points to `pdd test --help --all`, prints nothing to stderr, and exits with code 0.
3. `pdd lint --help` lists the `pdd lint` forms including `pdd lint --ai`, prints nothing to stderr, and exits with code 0.
4. `pdd check`, `pdd check --lint`, `pdd try`, `pdd simulate`, `pdd sim` (with any options, help flags, or after `pdd help`) each print nothing to stdout, print one refusal line to stderr naming the removed command and replacement, and exit with code 2 without side effects.
5. `pdd test --bogus` prints a usage error to stderr with no "Unknown command" and no "was removed", prints nothing to stdout, and exits with code 2.
6. `pdd prompts/app.prompt.md`, `pdd .`, `pdd --product`, and `pdd --stop` parse directly to the Prompt Interpreter without a subcommand, while typos like `pdd statis` exit with code 2 and `Unknown command "statis"`.

## What must not change

`pdd test`, `pdd lint`, and direct `pdd <PROMPT.md|STORY|.>` keep every supported option, effect, exit code, and wire contract (`check` and `try` wire commands, `/v1/try/...` paths, `.pdd/try` folder, scenario `"simulation"` keys, and `try_*` MCP tool names).

## Rules to check

- `pdd upgrade` accepts the same options and shows the same help as `pdd update`. Help and completion advertise only `update`.

- When the latest GitHub release is still publishing to npm, `pdd update` and `pdd upgrade` use the newest available npm version without downgrading. Both tell the developer to try again in a few minutes. On a supported platform, when npm serves the current version and its native package is missing, both commands reinstall that version with the native package. `pdd update --main` warns that its source install cannot run agy commands.

- Retired names (`check`, `check --lint`, `try`, `simulate`, `sim`, `workflow`) run nothing before refusing with exit 2 and one stderr line. Forbidden: help on stdout, a second line, a usage error about another option, "Unknown command", or any alias that still runs a removed name.
- No user-facing line that pdd writes itself names `pdd check`, `pdd try`, `pdd sim`, `pdd simulate`, or "Simulator", except the removal lines.
- Core command names (`test`, `lint`, `run`) live in one shared table (`NAMES`).
