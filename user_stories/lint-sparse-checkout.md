# Lint a sparse checkout

As a developer working on one project in a shared repository, I want to lint the files selected by Git and my new work, so that I can check my changes before running a repository-wide check.

## Acceptance criteria

1. **full-checkout** `pdd lint` in a full checkout with a valid catalog project prints "0 errors", counts one prompt, one Story, and one test, and exits with code 0. Restoring the full checkout gives the same result.
2. **new-local-project** After selecting only `/.gitignore` and adding an untracked game prompt, Story, and test, `pdd lint` counts just the game files, reports "Sparse checkout" and its excluded path count, and exits with code 0. `pdd lint --fix` reports `prompt-card-sync` for `.pdd/cards/game.prompt.svg` and "0 errors" in the same run.
3. **mixed-projects** With the catalog project present and the game project excluded, lint counts only the catalog project and exits with code 0. Draw checks the catalog cards and status lists only the catalog documents, with sparse scope shown in both commands.
4. **selected-deletion** Deleting a selected tracked prompt from disk gives exit code 1 and a missing-source error for that prompt.
5. **broken-link** A selected prompt that links a nonexistent required document gives exit code 1 and names the broken reference.
6. **excluded-dependency** When a selected prompt or Story needs a file outside the selected Git scope, lint gives exit code 1, names the excluded path, and explains how to include it or rerun in a full checkout.

```pdd-boundary
prompts/cli/repo-hygiene-lint.prompt.md
```
