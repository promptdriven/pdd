# Store prompt cards with generated files

As a maintainer reviewing prompts on GitHub, I want PDD to keep generated cards in one directory and maintain their links, so that I can browse the prompts and see their diagrams.

## Acceptance criteria

1. `pdd draw` writes cards for `prompts/cli/status.prompt.md` and `examples/demo/start.prompt.md` to `.pdd/cards/cli/status.prompt.svg` and `.pdd/cards/examples/demo/start.prompt.svg`, and inserts the image link to `../../.pdd/cards/cli/status.prompt.svg` in the status prompt.
2. In a Git worktree with a tracked `prompts/cli/status.prompt.svg` and a prompt linking to it, `pdd draw` stages the move, leaves no sibling card, and changes the prompt's link to `../../.pdd/cards/cli/status.prompt.svg`.
3. `pdd draw --check` reports the mapped status card as `fresh` after the move. If the mapped card is removed, the check reports `missing` and exits with code 1.
4. With the mapped card missing, plain `pdd lint` gives a `run pdd draw` hint and exits with code 0 when this is its only finding.
5. When Git ignores `.pdd/cards/`, `pdd draw` warns "Git ignores .pdd/cards/; update your Git ignore rules so prompt cards can be committed." It still writes the card and leaves the root `.gitignore` untouched.
