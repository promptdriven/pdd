# Move a repository’s prompt owners into its files

As the maintainer of a checkout with an owner list, I want to run a one-time migration so contributors can see the owner when they open an owned file.

## Acceptance criteria

1. `pdd migrate` exits 0, adds the owner line for `prompts/queue.prompt.md` in `queue.rs`, `worker.py`, `site.css`, and `service.toml`, preserves the shebang in `worker.py`, and removes `pdd-bindings.json`.
2. The same run prints "Unowned: settings.json" and preserves the contents of `settings.json`.
3. Running `pdd migrate` again prints "No pdd-bindings.json found.", exits 0, and makes no changes.
4. When `pdd-bindings.json` is malformed, `pdd migrate` prints "Invalid owner list: pdd-bindings.json." to stderr, exits 2, and makes no changes.
