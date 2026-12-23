# Bounded glob and regular expression matching

Prepares path globs and guarded regular expressions and computes SHA-256 digests.

Shared limits keep patterns predictable across callers. The same bytes yield the same content identifier everywhere.

**In short**
- Starts when the caller supplies a glob, regular expression or bytes to hash.
- Globs allow 256 bytes and 12 wildcards after the applicable normalization. Regular expressions allow 512 bytes and 8 flag bytes.
- An empty or rejected pattern returns no matcher.

![Inputs, outputs and dependencies of cli/infra-glob-regex](../../.pdd/cards/cli/infra-glob-regex.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `compile_glob_matcher` | Glob text | Optional matcher with raw pattern and path match | — | — |
| `compile_glob_matcher_with_ascii_case_pairs` | Glob text | Optional matcher with raw pattern and path match | — | — |
| `parse_regex_safe` | Pattern and flags | Optional compiled regular expression | — | — |
| `sha256_hex` | Bytes | Lowercase hexadecimal digest | — | — |

</details>

## Selecting files

Sam supplies `./docs/**/*.md` to select Markdown files. The matcher reports `docs/**/*.md` as its normalized pattern. It matches `docs/guide.md` and `docs/cli/help.md`. It rejects `src/cli.rs`. **A glob must match the entire normalized path.**

### `compile_glob_matcher`

**A whole `**` segment matches zero or more path segments.** Within a segment, `*` matches zero or more characters and `?` matches one Unicode scalar. Other characters compare literally and case sensitively. Normalize both pattern and candidate by trimming whitespace, mapping backslashes to slashes, removing one leading `./`, collapsing repeated slashes and trimming outer slashes. Empty candidates never match. Report that normalized pattern from `raw`.

An empty normalized pattern or one over `256` bytes yields no matcher. A segment of all stars and length at least `2` counts as one `**`. Collapse repeated stars within other segments and adjacent `**` segments for matching and wildcard counting. More than `12` resulting wildcards yields no matcher.

### `compile_glob_matcher_with_ascii_case_pairs`

**A bracketed ASCII letter written once in each case matches either case of the letter.** This operation uses the same normalization, wildcard semantics and limits as `compile_glob_matcher`. Each pair consumes one character. Standalone brackets and every other bracket expression yield no matcher. With `Docs/[aA]?`, `Docs/Ab` matches and `docs/Ab` does not. Callers of `compile_glob_matcher` still match both brackets literally.

### `parse_regex_safe`

**Both the safety restrictions and the Rust regular expression engine must accept the pattern.** A pattern of `0` or more than `512` bytes, or flags longer than `8` bytes, gives no expression. Ignore `g` and `y`. Deduplicate `i`, `m`, `s` and `u`. Apply case-insensitive, multiline and dot-all matching for `i`, `m` and `s`. The `u` flag affects safety checks with `i`. Any other flag yields no expression.

Reject backreferences, group nesting beyond `16`, quantification of groups containing quantifiers, repeated groups with ambiguous alternatives, and consecutive unbounded atoms or more than `3` unbounded quantifiers in a branch. Repeated alternatives must have distinct literal starts under the applicable case comparison. Case-insensitive Unicode matching disallows repeated alternation. The regex engine can also reject constructs that the safety checks permit.

### `sha256_hex`

**Return the SHA-256 digest as exactly `64` lowercase hexadecimal characters.** Hash the supplied bytes as they are, including empty input and any trailing newline.
