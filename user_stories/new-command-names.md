# Use one name for each command

As a developer using PDD in the terminal, I want help to show the canonical command for each workflow step (`pdd <PROMPT.md|STORY|.>`, `pdd test`, `pdd lint`, `pdd draw`, `pdd prove`, and `pdd update`), so that every command has one obvious form.

## Acceptance criteria

1. **root-and-update-help** `pdd --help` lists `pdd <PROMPT.md|STORY|.>`, `pdd test`, `pdd lint`, `pdd draw`, `pdd prove`, and `pdd update`, prints nothing to stderr, and exits with code 0. `pdd update --help` shows `pdd update` and the Rust cargo install command for main. The compatibility alias `pdd upgrade --help` also shows `pdd update`.
2. **test-help-modes** `pdd test --help` lists the everyday `pdd test` modes (`pdd test`, `--target code`, `--files`, `--read`, and `--screen`), names the `Prompt Interpreter`, points to `pdd test --help --all`, prints nothing to stderr, and exits with code 0.
3. **lint-help-modes** `pdd lint --help` lists `pdd lint` and `pdd lint --ai` (without `pdd lint --graph`), while `pdd status --help` lists `pdd status --graph`, each printing nothing to stderr with exit code 0.
4. **draw-and-prove-help** `pdd draw --help` and `pdd prove --help` show their usage, options, and exit codes offline, print nothing to stderr, and exit with code 0.
5. **test-unknown-option** `pdd test --bogus` prints a usage error to stderr naming the unknown option without "Unknown command", prints nothing to stdout, and exits with code 2.
6. **direct-help-and-refusals** `pdd . --help` shows `pdd [options] <PROMPT.md|STORY|.> [args...]` and `Prompt Interpreter` with exit code 0, while unknown commands like `pdd run --help`, `pdd check`, `pdd check --lint`, `pdd try`, `pdd sim`, `pdd simulate`, `pdd migrate`, and typos like `pdd statis` print `Unknown command "<word>". Run pdd --help to see the commands.` (or `Unknown help command "<word>". Run pdd --help to see the commands.` after `pdd help`) to stderr (never mentioning "was removed") and exit with code 2.

## What must not change

- Direct `pdd <PROMPT.md|STORY|.>`, `pdd test`, `pdd lint`, `pdd draw`, `pdd prove`, and `pdd update` keep every supported option, effect, exit code, and wire contract.

## Rules to check

- The compatibility alias `pdd upgrade` accepts the same options and shows the same help as `pdd update`. Help and shell completion advertise `pdd update`.
- `pdd <PROMPT.md|STORY|.>` and bare `pdd` (with `pdd.json` `"entry"`) open the Prompt Interpreter without colliding with unknown command typos, while unknown commands such as `pdd run` exit with code 2.
- Core command names live in one shared command catalog so help, argument parsing, and completion stay aligned.
