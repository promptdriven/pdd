# Store prompt cards with generated files

As a maintainer reviewing prompts on GitHub, I want PDD to keep generated cards in one directory and maintain their links, so that I can browse the prompts and see their diagrams.

## Acceptance criteria

1. Bare `pdd draw` writes `.pdd/cards/cli/status.prompt.svg`, inserts the link to `../../.pdd/cards/cli/status.prompt.svg` in the status prompt, and skips `examples/demo/start.prompt.md`. Drawing that example explicitly writes `.pdd/cards/examples/demo/start.prompt.svg`.
2. From outside the Git worktree, `pdd draw /migration/prompts/cli/status.prompt.md` stages the tracked sibling card's move inside the worktree, leaves no sibling card, and changes the prompt's link to `../../.pdd/cards/cli/status.prompt.svg`.
3. `pdd draw --check` reports the mapped status card as `fresh` after the move. If the mapped card is removed, the check reports `missing` and exits with code 1.
4. With the mapped card missing, read-only `pdd lint --no-fix` reports `prompt-card-missing` with a `run pdd draw` hint and exits with code 0 when this is its only finding.
5. When Git ignores `.pdd/cards/`, `pdd draw` warns "Git ignores .pdd/cards/; update your Git ignore rules so prompt cards can be committed." It still writes the card and leaves the root `.gitignore` untouched.
6. When `.pdd/.gitignore` contains only the generated `*` rule with CRLF endings, `pdd draw` adds exceptions for cards, records, the live test runbook, and the ignore file itself, preserving CRLF.
