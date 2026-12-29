# See when passing verification needs a recheck

As a maintainer reviewing a changed worktree, I want passing verification to leave evidence I can commit, so that anyone can use status to see what needs a recheck.

## Acceptance criteria

1. A passing `pdd test --target code quote` records code verification for `prompts/quote.prompt.md` in `.pdd/records/prompts/quote.json`. With matching files, `pdd status --json` reports an empty `staleness` list.
2. A failed or dry-run check leaves the saved record unchanged.
3. After the prompt changes, a passing hosted `pdd test quote` saves prompt verification alongside the earlier code verification. `pdd status` still warns "prompt changed -> update code & re-run pdd test --target code".
4. When `src/quote.rs` is removed and `src/new_quote.rs` becomes owned, `pdd status --json` reports both paths in the `code` warning. It also reports `contract` and `story` warnings for edits to `contracts/quote.md` and `user_stories/quote.md`. Staleness warnings leave the exit code at 0.
5. A passing `pdd test --target both quote` saves matching evidence for both targets and clears the warnings. A prompt with no record produces no warning.
6. If `quote` and `quote-discount` use the same prompt and both Stories have changed since the last full check, passing `pdd test --target code quote` leaves the saved record unchanged. `pdd status --json` still reports `user_stories/quote.md` and `user_stories/quote-discount.md` in the `story` warning.
7. Editing only a related scenario JSON file (leaving prompt, code, contracts, and Story prose unchanged) marks that prompt stale with kind `scenario` so `pdd test --stale` selects it, while older records that omit `scenarios` do not emit false `scenario` warnings in `pdd status`.

```pdd-boundary
prompts/cli/verification-records.prompt.md
```
