# Configure verification for a branch

As a developer adding a repository check, I want to set the command and time limit in `pdd.json`, so that `pdd prove` can run the same check on my machine and in CI.

## Acceptance criteria

1. **match-check** `pdd prove` accepts a `verify.checks` entry named `coffee` with command `echo coffee` and matches it when `src/coffee.rs` changes.
2. **validate-timeout** `pdd prove` accepts a `verify.timeout_minutes` setting of 25 for each command and rejects 0.
3. **accept-legacy-config** An existing `verify.paths` entry named `coffee` still selects the same command, and a legacy `verify.formal_command` of `echo formal` still runs with the migration hint.
4. **warn-retired-report** With `verify.report` set to "proof.json", I get one warning and no configuration errors.

```pdd-boundary
prompts/cli/prove.prompt.md
```
