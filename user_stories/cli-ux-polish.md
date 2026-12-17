# Actionable CLI errors, inline option values, and focused help

As a developer using `pdd` in the terminal, I want `--flag=value` syntax, specific error messages, and focused help for every subcommand, so that I can fix mistakes immediately without guessing.

## Acceptance criteria

1. **inline-option-values** `parseArgv` accepts `--option=value` across commands (such as `pdd test --timeout=5`, `pdd lint --max-warnings=0`, `pdd draw --theme=dark`, and `pdd run prompts/app.prompt.md --call=render`) and rejects unexpected `=value` on boolean flags (`pdd lint --json=true`) and blank `--opt=` values (`pdd prove --base=`) with exit code 2.
2. **actionable-value-and-dup-errors** Invalid enum or numeric option values (`pdd draw --theme sepia`, `pdd test --timeout abc`, `pdd test --timeout 999`) and duplicate non-repeatable flags (`pdd lint --diff --diff`) fail with exit code 2, naming the offending option, valid choices or bounds, and `pdd <subcommand> --help`.
3. **missing-operand-and-subcommand-errors** Missing required operands (`pdd owner`, `pdd accounts show`, `pdd completion`) and unknown subcommands (`pdd accounts bogus`, `pdd vector bogus`, `pdd jit bogus`) fail with exit code 2, naming the missing operand or unknown subcommand and `pdd <command> --help`.
4. **bare-vector-help** Bare `pdd vector` prints focused `pdd vector --help` on stdout, prints nothing to stderr, and exits with code 0.
5. **focused-help-coverage** `pdd metrics --help`, `pdd jit --help`, `pdd completion --help`, `pdd accounts show --help`, and `pdd test --help` (with a basic Story example) print focused help within 79 columns, print nothing to stderr, and exit with code 0.

## Rules to check

- Invalid options, bad values, missing operands, and unknown subcommands never fall back to the generic `Unsupported command or options in pdd. Run pdd --help for local authoring tools.` line. Forbidden: running any side effect or touching files on exit 2.
- `--` passthrough and tool wrapper passthrough (`pdd agy --account=work`) preserve `=value` tokens verbatim. Forbidden: splitting tokens after `--` or inside wrapper passthrough routes.
