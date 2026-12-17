# Guard diffs against tampering

As a reviewer running `pdd lint --diff`, I want binary diffs and diff-hiding `.gitattributes` changes reported as warnings, so that a branch cannot silently hide edits and `--fail-on-warning` blocks it.

## Acceptance criteria

1. **flag-gitattributes-tamper** Running `check_diff_tamper` when `.gitattributes` adds `*.rs binary` on line 1 and `*.prompt.md diff=hide` on line 2 emits two `warn` findings with code `diff-gitattributes-tamper` for `.gitattributes` at lines 1 and 2.
2. **flag-binary-and-rename** Running `check_diff_tamper` with numstat entries for `assets/payload.bin` and a renamed binary moving from `assets/old.bin` to `assets/new.bin` emits two `warn` findings with code `diff-binary-entry` for `assets/new.bin` and `assets/payload.bin` at line 1.
3. **allow-benign-and-unchanged** Running `check_diff_tamper` when `.gitattributes` keeps an unchanged `*.png binary` rule and adds `*.prompt.svg linguist-generated=true`, with only a text numstat entry `3\t1\tsrc/app.rs`, returns zero warnings.
