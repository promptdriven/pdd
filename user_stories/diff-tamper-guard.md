# Guard diffs against tampering

As a reviewer running `pdd lint --diff`, I want binary diffs and diff-hiding `.gitattributes` changes reported as warnings, so that a branch cannot silently hide edits and `--fail-on-warning` blocks it.

## Acceptance criteria

1. **flag-gitattributes-tamper** Running `check_diff_tamper` when `.gitattributes` adds `*.rs binary` on line 1 and `*.prompt.md diff=hide` on line 2 emits two `warn` findings in category `diff gate` with code `diff-gitattributes-tamper` and rerun `pdd lint --diff` for `.gitattributes` at lines 1 and 2.
2. **flag-binary-and-rename** Running `check_diff_tamper` with numstat entries for `assets/payload.bin` and a renamed binary moving from `assets/old.bin` to `assets/new.bin` emits two `warn` findings in category `diff gate` with code `diff-binary-entry` and rerun `pdd lint --diff` for `assets/new.bin` and `assets/payload.bin` at line 1.
3. **allow-benign-and-unchanged** Running `check_diff_tamper` when `.gitattributes` keeps an unchanged `*.png binary` rule and adds `*.prompt.svg linguist-generated=true`, with only a text numstat entry `3\t1\tsrc/app.rs`, returns zero warnings.
4. **skip-text-rename-and-flag-modified-driver** Running `check_diff_tamper` when `sub/.gitattributes` changes `*.md diff=old` to `*.md diff=new` while keeping `*.png binary`, alongside a non-binary rename (`1\t0\t` from `src/old.rs` to `-\t-\tsrc/tricky.rs`) and a deleted binary (`-\t-\t` with `assets/deleted.bin` and empty new path), emits two `diff gate` warnings: `diff-binary-entry` for `assets/deleted.bin` at line 1 and `diff-gitattributes-tamper` for `sub/.gitattributes` at line 1, without flagging the text rename.

## Rules to check

- Newly added or altered diff-hiding `.gitattributes` rules and binary diff entries always surface as `diff gate` warnings. Forbidden: silently skipping a binary diff entry or flagging unchanged rules, benign attributes, or non-binary renames.

```pdd-boundary
prompts/cli/repo-hygiene-lint.prompt.md
```
