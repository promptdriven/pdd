# Keep map dependencies when checking a Story

As a developer checking a screen flow, I want to lint the same full v1 test I preview, so that I can keep files reached only through its app map.

## Acceptance criteria

1. **keep-map** Both `pdd lint --json` and `pdd lint --json user_stories/title.md` accept a full v1 test listing `map.json`. `pdd test --files --json title` includes the Story, test, entry prompt, map, screen, handler, contract and stylesheet.
2. **no-map** Omitting the list or using an empty list leaves just the Story, test and entry prompt.
3. **bad-list** A scalar, repeated path or parent-directory path reports `invalid-app-maps`.
4. **missing-map** An unavailable map reports `source-unavailable`.
5. **grouped-test** A header-free grouped test with the declaration still reports `invalid-document`.
