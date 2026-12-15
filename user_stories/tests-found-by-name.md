# Find each Story's test by its name and folder

As a developer organizing Story scenarios in a repository, I want `pdd test` and `pdd lint` to discover each Story's scenario strictly by filename and folder at any size up to the upload limit, so that missing, duplicate, or invalid tests are reported clearly.

## Acceptance criteria

1. For Story `user_stories/S.md` (including subfolders), `S.json` and variant `S.<variant>.json` in any path containing a `test` or `tests` folder (such as `tests/S.json`, `test/runtime/S.json`, or `runtime/tests/S.json`) are discovered strictly by filename and folder at any size up to the 10 MB / 10,000-file upload limit, even when `schema_version` appears after the first 64 KiB.
2. A Story with no matching scenario prints `Warning: user_stories/phone/p17.md has no test: expected tests/p17.json (or p17.json in any test or tests folder).`; selecting it directly with `pdd test p17` exits with code 2 and the same sentence rather than "Unknown story".
3. When `pdd lint` sees a plain JSON tooling config such as `tests/settings.json` or a test vector under `tests/fixtures/`, it emits no orphan warning.
4. A selected test that is invalid JSON, unreadable, over the upload limit (naming the largest files and limit), or has a conflicting `story_path` is refused with its filename while other Stories continue; `pdd test nope` exits with code 2 and lists every Story with its test file or expected path.
5. When `pdd lint --remote` targets named tests, the Prompt Interpreter lint request lists only the selected tests and their linked prompt dependencies without duplicates.

## Rules to check

- Two files with the same name for one Story (such as `test/runtime/p17.json` and `tests/p17.json`) or a file matching two Stories (such as `tests/a.b.json` with Stories `a` and `a.b`) fail with an error naming both paths or Stories in both `pdd test` and `pdd lint`, and check neither.
- Unmatched PDD scenarios print `Warning: tests/notes.json matches no Story (user_stories/**/notes.md).` or a plural count pointing to `pdd test --files`. Non-PDD fixtures and unreadable files emit no orphan warning.

- Discovery matches every Story's `S.json` and `S.<variant>.json` strictly by filename and folder and reads matched tests in full up to the upload limit.
- For unmatched JSON files in `test` or `tests` folders, bounded safe prefix inspection avoids false orphan warnings on polyglot fixtures while still warning on genuine orphan PDD scenarios.
- Native Rust tests in `crates/pdd-core` verify filesystem discovery, duplicate/ambiguous errors, and scoped upload boundaries against temporary Git repositories.

```pdd-boundary
prompts/cli/test-selection.prompt.md
```
