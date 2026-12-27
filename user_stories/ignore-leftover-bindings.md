# Ignore leftover pdd-bindings.json in local commands

As a maintainer adopting PDD incrementally on an existing repository, I want `pdd status` and `pdd owner` to ignore any leftover `pdd-bindings.json` at the repository root, so that teams can update prompts and Stories incrementally without getting blocked.

## Acceptance criteria

1. **status-ignores-bindings** Running `pdd status --json` in a Git repository that still has a root `pdd-bindings.json` alongside `prompts/queue.prompt.md` exits with code 0, prints nothing to stderr, and reports `schema_version` `"pdd.status.v1"` with 1 prompt.
2. **owner-ignores-bindings** Resolving ownership for `src/queue.rs` (carrying `// Prompt: prompts/queue.prompt.md`) and `src/unowned.rs` (listed only in a leftover `pdd-bindings.json`) returns `owner` `"prompts/queue.prompt.md"` with `source` `"header"` for `src/queue.rs` and `owner` `null` with `owners` `[]` for `src/unowned.rs`.

## Rules to check

- A leftover `pdd-bindings.json` never blocks `pdd status` or `pdd owner` and never confers ownership. Forbidden: exiting with code 2 because `pdd-bindings.json` exists, or assigning an owner from `pdd-bindings.json` without a top-of-file `Prompt:` header.
