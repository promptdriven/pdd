# Use one name for each command

As a developer using PDD in the terminal, I want help to show the canonical command for each workflow step (`pdd run`, `pdd test`, `pdd lint`, `pdd draw`, `pdd prove`, and `pdd update`), so that every command has one obvious form.

## Acceptance criteria

1. `pdd --help` lists `pdd run <PROMPT.md|STORY|.>`, `pdd test`, `pdd lint`, `pdd draw`, `pdd prove`, and `pdd update`, prints nothing to stderr, and exits with code 0. `pdd update --help` shows `pdd update` and the Rust cargo install command for main. The compatibility alias `pdd upgrade --help` also shows `pdd update`.
2. `pdd test --help` lists the everyday `pdd test` modes (`pdd test`, `--target code`, `--files`, `--read`, and `--screen`), names the `Prompt Interpreter`, points to `pdd test --help --all`, prints nothing to stderr, and exits with code 0.
3. `pdd lint --help` lists `pdd lint`, `pdd lint --ai`, and `pdd lint --graph`, prints nothing to stderr, and exits with code 0.
4. `pdd draw --help` and `pdd prove --help` show their usage, options, and exit codes offline, print nothing to stderr, and exit with code 0.
5. `pdd test --bogus` prints a usage error to stderr naming the unknown option without "Unknown command", prints nothing to stdout, and exits with code 2.
6. `pdd run --help` and `pdd . --help` show `pdd run [options] <PROMPT.md|STORY|.> [args...]` and `Prompt Interpreter` with exit code 0, while typos like `pdd statis` print `Unknown command "statis". Run pdd --help to see the commands.` to stderr and exit with code 2.

## What must not change

- `pdd run`, `pdd test`, `pdd lint`, `pdd draw`, `pdd prove`, and `pdd update` keep every supported option, effect, exit code, and wire contract.

## Rules to check

- The compatibility alias `pdd upgrade` accepts the same options and shows the same help as `pdd update`. Help and shell completion advertise `pdd update`.
- `pdd run <PROMPT.md|STORY|.>` and shorthand `pdd <PROMPT.md|STORY|.>` open the Prompt Interpreter without colliding with unknown command typos.
- Core command names live in one shared command catalog so help, argument parsing, and completion stay aligned.
