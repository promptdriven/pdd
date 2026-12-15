# Repository path rules and install root lookup

Classifies repository paths, prepares path text for display, and locates installed PDD skills.

Callers need consistent path rules and a skill location based on the installation or user environment.

**In short**
- Starts with a path string, a display value or package lookup inputs.
- Canonical repository paths fit in 1000 bytes. Package discovery checks up to three executable ancestors.
- Invalid repository paths return false. Lookup can return no root or provide a fallback, depending on the entry point.

![Inputs, outputs and dependencies of cli/infra-path](../../.pdd/cards/cli/infra-path.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `is_canonical_repo_path` | Path text | Boolean | — | — |
| `normalize_posix_path`, `join_posix` | Path text, or base and target | Normalized path text | — | — |
| `posix_dirname`, `posix_basename`, `rel_posix` | Path text, or native root and target | Path component or optional repository-relative path | — | — |
| `ends_with_ascii_ci`, `strip_suffix_ascii_ci` | Text and suffix | Boolean or optional remaining text | — | — |
| `is_secret_path` | Path text | Boolean | — | — |
| `sanitize_one_line`, `display_path` | Text and character limit, or path text and optional home | Display text | — | — |
| `resolve_package_root_from`, `resolve_package_root_with_fallback`, `resolve_package_root` | Optional executable and environment, or current executable and environment | Optional or resolved installation path | — | `fs.stat`, `env.home` |

## External ports

- `fs.stat`
- `env.home`

</details>

## Working with repository paths

Sam checks that `docs/guide.md` is suitable for a repository lookup. Joining `docs` and `../README.md` gives `README.md`. If the tool displays `/home/sam/work` with `/home/sam` as home, Sam sees `~/work`. A package lookup finds installed skill files independently of his current checkout. **Text path rules are lexical, with filesystem access reserved for locating the installation.**

### `is_canonical_repo_path`

**A canonical path is relative, nonblank and composed of safe slash-separated segments.** Reject over `1000` bytes, a leading slash or ASCII drive prefix, backslashes, bytes `0x00..0x1f` and `0x7f`, and segments that are empty, `.`, `..` or any ASCII case of `.git`. Trimming checks blankness only.

### `normalize_posix_path`

**Normalize slash-separated paths while keeping unresolved leading parents in relative paths.** Remove empty segments and `.`, cancel parents against prior ordinary components, and clamp absolute paths at `/`. An empty relative result is `.`. Backslashes remain literal.

### `join_posix`

**An absolute target replaces the base.** For relative targets, join with a slash unless the base is empty or `.`, then normalize the result.

### `posix_dirname`

**Take the prefix before the last slash.** Return `.` for a slashless input and `/` when the last slash is at the beginning.

### `posix_basename`

**After removing trailing slashes, take the text after the last slash.** A path made entirely of slashes has an empty basename.

### `rel_posix`

**Return the native path components under the supplied root joined by slashes.** A failed lexical prefix check or non-UTF-8 component yields no result. The root relative to itself is empty.

### `ends_with_ascii_ci`

**Compare suffix bytes without ASCII case.** Non-ASCII letters compare by their bytes.

### `strip_suffix_ascii_ci`

**Return the original prefix when the suffix matches without ASCII case.** Return no value when there is no match or a valid text slice cannot be returned.

### `is_secret_path`

**Flag recognized credential and state paths by their spelling.** Flag basenames beginning with `.env`, credential names `auth.json`, `credentials.json`, `id_rsa`, `id_ed25519`, `id_ecdsa`, `id_dsa`, `.npmrc`, `.netrc`, `.git-credentials` and `.pypirc`, and basenames longer than their matching suffix `.pem`, `.key`, `.p12`, `.pfx`, `.keystore`, `.tfstate` or `.tfvars`. Flag any slash-delimited component `secrets`, `.ssh`, `.codex`, `.terraform` or `.aws`. Also flag paths ending with `.docker/config.json` at a component boundary and ASCII case-insensitive endings `.pdd/agents.json` or `.config/pdd/agents.json` at a component boundary. The other comparisons are case sensitive.

### `sanitize_one_line`

**Replace controls U+0000–U+001F and U+007F–U+009F with spaces, then retain up to the requested number of Unicode scalars.**

### `display_path`

**Display a supplied home or its descendant with a leading tilde.** Trim trailing slashes and backslashes from home. Use the original path for a missing or empty home or when the prefix does not end at a path boundary.

### `resolve_package_root_from`

**A nonblank trimmed `PDD_PACKAGE_ROOT` wins without a filesystem check.** Otherwise check the parent and up to two more ancestors of the canonicalized executable, using its supplied path if canonicalization fails. Check each candidate directly and then its `share/pdd` child for a regular `skills/pdd/SKILL.md` file. Next check `~/.agents`, absolute `CLAUDE_CONFIG_DIR` or `~/.claude`, `~/.gemini`, `~/.gemini/config`, and absolute `CODEX_HOME` or `~/.codex` in order. Home comes from an absolute trimmed `HOME` or the platform’s absolute user home. Missing candidates yield no result.

### `resolve_package_root_with_fallback`

**When lookup finds no installation, use `~/.agents`, the executable’s parent, or `/usr/local/share/pdd` in that order.**

### `resolve_package_root`

**Use the current executable and process environment with the same fallback.**
