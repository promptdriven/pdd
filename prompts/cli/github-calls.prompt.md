# GitHub repository names and replies

Validates GitHub repository names, reads them from origin URLs, and parses raw HTTP replies.

Callers can identify the intended repository and read cache and rate-limit headers without contacting GitHub.

**In short**
- Starts with a repository name, origin URL, or HTTP reply.
- Repository names have two slash-separated parts. Reply statuses start with three digits.
- Unrecognized origins and replies return no value. Invalid explicit names get a diagnostic.

![Inputs, outputs and dependencies of cli/github-calls](../../.pdd/cards/cli/github-calls.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `same_repo` | Two names | Boolean | — | — |
| `is_valid_repo_name` | Repository name | Boolean | — | — |
| `validate_repo_name` | Repository name | Trimmed name | Invalid repository diagnostic | — |
| `github_origin_repository` | Remote URL | Optional repository name | — | — |
| `github_reply` | Raw HTTP reply | Optional `{status, etag, link, rate, body}` | — | — |

</details>

## From an origin to a reply

Sam opens a repository with origin `git@github.com:owner/demo.git`. PDD identifies it as `owner/demo`. An explicit target of `Owner/Demo` compares equal. A saved HTTP reply gives Sam its status, cache tag and body. **The caller supplies every input, so these operations make zero network calls.**

### `same_repo`

**Two strings compare equal when they differ only in ASCII letter case.** The comparison uses the original strings, including any whitespace, and accepts inputs of any shape.

### `is_valid_repo_name`

**Each part must start with an ASCII letter or digit.** The remaining characters in each part may also include `_`, `-`, and `.`. Match the entire raw string with exactly one slash.

### `validate_repo_name`

**An explicit name is trimmed and may start either part with punctuation.** Each nonempty part permits ASCII letters, digits, `_`, `-`, and `.`.

- Wrong shape or characters → `Invalid repository "<input>". Expected OWNER/REPO (for example "owner/repo").`
- Either part is exactly `.` or `..` → `Invalid repository "<input>". Expected OWNER/REPO without "." or ".." path segments.`

Both diagnostics quote the original input.

### `github_origin_repository`

**A trimmed GitHub origin yields a strict repository name or no value.** Accept HTTPS and SSH URLs and the `git@github.com:owner/repo.git` form. The parsed host must be `github.com`. Return no value for a parsed port, query, fragment, password, or username other than the SSH user `git`. The URL parser normalizes default HTTPS ports and URL paths. Strip one leading slash and one case-sensitive `.git` suffix, then apply the strict name rule.

### `github_reply`

**A reply beginning with `HTTP/`, a version, whitespace and three status digits yields its status and trimmed body.** Otherwise return no value. Split headers from body at the first CRLF blank line if present, or the first LF blank line. Without a separator the body is empty. Header names compare without ASCII case and the first occurrence wins. `ETag` and `Link` values are trimmed.

Rate information exists when `X-RateLimit-Remaining` parses as an unsigned 64-bit integer. A missing or blank resource gives `core`. An invalid or absent limit or reset is omitted. The limit is unsigned and reset is signed seconds converted to milliseconds with saturation. A reset of `1700000000` seconds gives `resetAt: 1700000000000`.
