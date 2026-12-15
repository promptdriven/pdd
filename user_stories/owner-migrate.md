# Move a repository’s prompt owners into its files

As the maintainer of a checkout with older owner and test formats, I want to convert both formats in one run so contributors can find owners and keep tests attached to the same promises.

## Acceptance criteria

1. **move-owners** `pdd migrate` exits 0, adds the owner line for `prompts/queue.prompt.md` in `queue.rs`, `worker.py`, `site.css`, and `service.toml`, preserves the shebang in `worker.py`, and removes `pdd-bindings.json`.
2. **unowned-file** The same run prints "Unowned: settings.json" and preserves the contents of `settings.json`.
3. **repeat-run** Running `pdd migrate` again prints "No pdd-bindings.json found.", exits 0, and makes no changes.
4. **invalid-list** When `pdd-bindings.json` is malformed, `pdd migrate` prints "Invalid owner list: pdd-bindings.json." to stderr, exits 2, and makes no changes.
5. **name-checks** In a checkout without `pdd-bindings.json`, `pdd migrate` still names the Story promise "Return red.", changes its old check group from "1" to "return-red", and exits 0. A second run makes no changes.
6. **independent-groups** With an unresolved call in `tests/broken.json`, `pdd migrate` exits 2, identifies that file, leaves its Story and the owner list unchanged, and still names "Return red." in the other Story.
