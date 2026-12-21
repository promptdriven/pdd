# Runtime upload scope

Parses `pdd.json` hosted upload rules (`runtime.root` and `runtime.upload_allowlist`) and decides fail-closed whether a repository path may be packaged or uploaded to the hosted Prompt Interpreter.

Private repositories keep application code, deployment configs, and internal docs alongside PDD specs. Without a declarative fail-closed upload boundary in `pdd.json`, teams must ban unscoped repo-root commands and maintain brittle shadow-copy scripts that break local guardrails and binding coverage.

**In short**
- Starts when a hosted command (`pdd test`, `pdd lint --remote`, `pdd <PROMPT.md|STORY|.>`, `pdd mcp`, or `pdd test --jit`) or `pdd lint` reads `pdd.json`.
- Limits: at most `12` wildcards per allowlist glob, at most `256` characters per pattern, and zero symlinks, secret paths, `.git/`, or `.pdd/` entries ever admitted.
- When it says no: malformed `runtime` config refuses with `runtime-config-invalid`, symlinked or unreadable `pdd.json` refuses with `runtime-config-unsafe`, symlinks refuse with `runtime-upload-symlink`, and paths outside the allowlist refuse with `runtime-upload-outside-allowlist` (all exit `4`).

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/runtime-upload-scope](../../.pdd/cards/cli/runtime-upload-scope.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_runtime_upload_policy` | `{ config_json: text }` | `{ configured: bool, root: text or null, upload_allowlist: text[] or null }` | `runtime-config-invalid` | — |
| `allows_upload_path` | `{ policy, path: text, workspace_allowed_paths?: text[] }` | `{ allowed: bool, reason?: text }` | — | — |
| `validate_upload_entries` | `{ policy, entries: { path: text, is_symlink: bool, has_symlink_ancestor: bool }[], workspace_allowed_paths?: text[] }` | `{ ok: bool, allowed_paths: text[], rejected: { path: text, code: text }[] }` | `runtime-upload-symlink`, `runtime-upload-outside-allowlist` | — |

## Dependencies

- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## Scoping hosted uploads from the repository root

Nora keeps `src/billing.py`, `prompts/modules/billing.prompt.md`, and a hosted `runtime/` folder in one private repository. She adds `"runtime": {"root": "runtime", "upload_allowlist": ["runtime/prompts/**", "runtime/user_stories/**", "runtime/tests/**", "runtime/contracts/**"]}` to root `pdd.json`. When Nora runs `pdd lint`, `pdd status`, `pdd owner`, `pdd prove`, or `pdd test --target code` at the repository root, every local file remains visible. When she runs `pdd test --files`, `pdd test`, `pdd lint --remote`, `pdd <PROMPT.md|STORY|.>`, or `pdd mcp`, only non-symlink files inside `runtime/` matching `upload_allowlist` can be packaged or uploaded, while `pdd-bindings.json` stays readable locally at the repository root. **Any symlink or path outside the configured `runtime` boundary stops the hosted run with exit `4` before any bytes leave the machine.**

## Parsing `pdd.json` runtime scoping

### `parse_runtime_upload_policy`

Reads the `"runtime"` section of `pdd.json` and returns the normalized policy `{ configured, root, upload_allowlist }`.

**Any unknown key, traversal segment, or malformed pattern inside `"runtime"` fails closed rather than falling back to unscoped uploads.**

```mermaid
flowchart TD
  A["Read pdd.json text"] --> B{"Valid JSON object?"}
  B -- No --> N1["Refuse invalid config"]
  B -- Yes --> C{"Has non-null runtime?"}
  C -- No --> D["Return unconfigured policy"]
  C -- Yes --> E{"Keys and patterns valid?"}
  E -- No --> N1
  E -- Yes --> F["Return normalized policy"]
```

When `pdd.json` omits `"runtime"` or sets `"runtime": null`, return `{ configured: false, root: null, upload_allowlist: null }`. When `pdd.json` on disk is a symlink, non-regular file, oversized (over `10 MiB`), or unreadable, the host fails closed with `runtime-config-unsafe` (exit `4`).

It says no with `runtime-config-invalid` in any of these cases:

- `config_json` is not valid JSON or its root is not a JSON object
- `"runtime"` is not a JSON object
- `"runtime"` contains any key other than `"root"` and `"upload_allowlist"` (for example `"allowlist"` or `"uploadAllowlist"`)
- both `"root"` and `"upload_allowlist"` are omitted or `null`
- `"root"` is not a non-empty safe repository-relative directory path (rejects whitespace padding, empty string, `"."`, `"./"`, leading `/` or `~`, Windows drive prefix like `C:`, `\`, control bytes, glob characters `*`, `?`, `[`, `]`, `{`, `}`, `:`, `$`, `%`, empty `//` segments, `.` or `..` segments, or `.git`/`.pdd` segments); valid values normalize to a single trailing `/` (for example `"runtime"` becomes `"runtime/"`)
- `"upload_allowlist"` is not a JSON array of strings (an empty array `[]` is valid and denies every path)
- any entry in `"upload_allowlist"` is empty, has leading or trailing whitespace, exceeds `256` characters, starts with `/` or `~`, has a Windows drive prefix, contains `\`, control bytes, `[`, `]`, `{`, `}`, `:`, `$`, or `%`, has a trailing `/` together with `*` or `?`, has an empty, `.`, `..`, `.git`, or `.pdd` segment, or uses more than `12` wildcards (`*`, `**`, `?`)

For example: `{"runtime":{"root":"runtime","upload_allowlist":["runtime/prompts/**"]}}` returns `{ configured: true, root: "runtime/", upload_allowlist: ["runtime/prompts/**"] }`, while `{"runtime":{"allowlist":["runtime/**"]}}` says no with `runtime-config-invalid`.

## Deciding whether a path may be uploaded

### `allows_upload_path`

Checks one repository-relative `path` against `policy` and optional `workspace_allowed_paths`, returning `{ allowed, reason? }`.

**A path is allowed only when it is canonical, non-secret, outside `.git/` and `.pdd/`, and permitted by every configured policy layer.**

When `policy.configured` is `false` and `workspace_allowed_paths` is omitted, return `{ allowed: true }` for any canonical, non-secret path outside `.git/` and `.pdd/`.

Check these rules in order:

1. Reject any non-canonical path (empty, leading `/`, Windows drive prefix, `\`, control bytes, empty `//` segments, `.` or `..` segments, or `.git` segment) → `{ allowed: false, reason: "non-canonical-path" }`.
2. Reject any secret path (`.env*`, `auth.json`, `credentials.json`, `id_rsa`, `id_ed25519`, `id_ecdsa`, `id_dsa`, `.npmrc`, `.netrc`, `.git-credentials`, `.pypirc`, `*.pem`, `*.key`, `*.p12`, `*.pfx`, `*.keystore`, `*.tfstate`, `*.tfvars`, or under `secrets/`, `.ssh/`, `.codex/`, `.terraform/`, `.aws/`, `.docker/config.json`, `.pdd/agents.json`, `.config/pdd/agents.json`), any `.pdd/` path, and `pdd-workspace.json` → `{ allowed: false, reason: "protected-path" }`.
3. When `policy.root` is set, require `path` to start with `policy.root` and have characters after it → otherwise `{ allowed: false, reason: "outside-runtime-root" }`.
4. When `policy.upload_allowlist` is set, require `path` to match at least one allowlist entry: a trailing-slash directory entry `dir/` matches paths starting with `dir/` with characters after it, a glob entry (`*`, `**`, `?`) matches full path segments, and a literal entry matches `path` exactly → otherwise `{ allowed: false, reason: "outside-upload-allowlist" }`.
5. When `workspace_allowed_paths` is provided, require `path` to match at least one `pdd-workspace.json` entry (strict intersection; neither policy can widen the other) → otherwise `{ allowed: false, reason: "outside-workspace" }`.

When both `policy.root` and `policy.upload_allowlist` are set, a path must satisfy both (`root` AND `upload_allowlist`).

For example: with `root: "runtime/"` and `upload_allowlist: ["runtime/prompts/**"]`, `"runtime/prompts/app.prompt.md"` returns `{ allowed: true }`, `"src/billing.py"` returns `{ allowed: false, reason: "outside-runtime-root" }`, and `"runtime/.env"` returns `{ allowed: false, reason: "protected-path" }`.

## Validating a candidate upload set

### `validate_upload_entries`

Audits every candidate upload entry (path plus symlink status) against `policy` and optional `workspace_allowed_paths`, returning `{ ok, allowed_paths, rejected }`.

**Any symlinked file, symlinked parent directory, or unallowlisted path in an upload set rejects the upload fail-closed with exit `4`.**

When `policy.configured` is `false` and `workspace_allowed_paths` is omitted, return `{ ok: true, allowed_paths, rejected: [] }` for canonical non-secret entries.

When `policy.configured` is `true`, check every entry in order:

- if `is_symlink` or `has_symlink_ancestor` is `true` → record `{ path, code: "runtime-upload-symlink" }`
- else if `allows_upload_path` returns `allowed: false` → record `{ path, code: "runtime-upload-outside-allowlist" }`
- otherwise keep `path` in `allowed_paths`

When `rejected` is empty, return `{ ok: true, allowed_paths, rejected: [] }`. When any entry is rejected, return `{ ok: false, allowed_paths: [], rejected }` (and callers refuse the run with exit `4`, reporting `runtime-upload-symlink` when any symlink was rejected, else `runtime-upload-outside-allowlist`).

For example: if `entries` contains `runtime/prompts/app.prompt.md` (regular) and `runtime/prompts/leak.prompt.md` (`is_symlink: true`), `validate_upload_entries` returns `{ ok: false, allowed_paths: [], rejected: [{ path: "runtime/prompts/leak.prompt.md", code: "runtime-upload-symlink" }] }`.
