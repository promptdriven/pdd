## Summary

<!-- Briefly explain what changed and why. Use `Closes #N` for finished issues, or `Refs #N` if more work remains. -->

Closes #

## Change type

- [ ] Small change (docs, templates, CI, or test upkeep — zero owned product files)
- [ ] Bug fix (reproduced first)
- [ ] Feature / behavior change (Prompt Space → Code Space)

## Verification

<!-- List the exact commands you ran and their real observed results (e.g., `pdd lint --diff origin/main`, `pdd draw --check`, `pdd test`, `cargo test`, `npm test`, and live runs on `./target/debug/pdd` for CLI changes). -->

```sh
# Exact commands and real results
```

**Not proved:** <!-- List anything you could not verify locally, or write "none". -->

## Checklist

- [ ] For behavior changes, Prompt Space was proved first (`prompts/*.prompt.md`, `.prompt.svg` cards via `pdd draw --check`, Stories, and tests updated and confirmed with `pdd lint` / `pdd test` before Code Space, with expected values taken from the prompt/Story rather than copied from code output).
- [ ] No existing tests, assertions, lint rules, or security checks were weakened or skipped.
- [ ] No tokens, credentials, private runtime/session links (`.../s/...`), internal repository names, or personal data appear in the diff, fixtures, or PR description.
- [ ] Ready for review against [CONTRIBUTING.md](https://github.com/promptdriven/pdd/blob/main/CONTRIBUTING.md) and [REVIEW.md](https://github.com/promptdriven/pdd/blob/main/REVIEW.md).
