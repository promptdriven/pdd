# Runtime upload scope

Parses `pdd.json` hosted runtime settings (`runtime.root`, `runtime.upload_allowlist`, and `runtime.include`), resolves legacy `pdd-source.json` fallback with deprecation warnings, and decides fail-closed whether a repository path may be packaged or uploaded to the hosted Prompt Interpreter.

Private repositories keep application code, deployment configs, and internal docs alongside PDD specs, and some repositories also need extra Git-visible files included in hosted uploads. Keeping upload boundaries and extra source includes together under `pdd.json` `runtime` removes root `pdd-source.json` sprawl while keeping `pdd.json` optional for standard repositories and keeping legacy `pdd-bindings.json` separate as a migration-only input for `pdd migrate`.

**In short**
- Starts when a hosted command (`pdd test`, `pdd lint --remote`, `pdd <PROMPT.md|STORY|.>`, `pdd mcp`, or `pdd test --jit`) or `pdd lint` reads `pdd.json` or legacy `pdd-source.json`.
- Limits: at most `12` wildcards per allowlist glob, at most `256` characters per pattern or include path, and zero symlinks, secret paths, `.git/`, or `.pdd/` entries ever admitted.
- When it says no: malformed `runtime` or `pdd-source.json` config refuses with `runtime-config-invalid`, symlinked or unreadable `pdd.json` or `pdd-source.json` refuses with `runtime-config-unsafe`, symlinks refuse with `runtime-upload-symlink`, and paths outside the allowlist refuse with `runtime-upload-outside-allowlist` (all exit `4`).

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/runtime-upload-scope](../../.pdd/cards/cli/runtime-upload-scope.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `parse_runtime_upload_policy` | `{ config_json: text }` | `{ configured: bool, root: text or null, upload_allowlist: text[] or null, include: text[] or null }` | `runtime-config-invalid` | — |
| `resolve_runtime_include` | `{ policy, legacy_source_json?: text or null }` | `{ include: text[] or null, source: "pdd.json" \| "pdd-source.json" \| "none", warning: text or null }` | `runtime-config-invalid` | — |
| `allows_upload_path` | `{ policy, path: text, workspace_allowed_paths?: text[] }` | `{ allowed: bool, reason?: text }` | — | — |
| `validate_upload_entries` | `{ policy, entries: { path: text, is_symlink: bool, has_symlink_ancestor: bool }[], workspace_allowed_paths?: text[] }` | `{ ok: bool, allowed_paths: text[], rejected: { path: text, code: text }[] }` | `runtime-upload-symlink`, `runtime-upload-outside-allowlist` | — |

## Dependencies

- [RuntimeBinding](../../contracts/cli.md#runtimebinding)

</details>

## Scoping hosted uploads from the repository root

Nora keeps `src/billing.py`, `prompts/modules/billing.prompt.md`, and a hosted `runtime/` folder in one private repository. She adds `"runtime": {"root": "runtime", "upload_allowlist": ["runtime/prompts/**", "runtime/user_stories/**", "runtime/tests/**", "runtime/contracts/**", "runtime/data/**"], "include": ["runtime/data/menu.json"]}` to root `pdd.json`. When Nora runs `pdd lint`, `pdd status`, `pdd owner`, `pdd prove`, or `pdd test --target code` at the repository root, every local file remains visible. When she runs `pdd test --files`, `pdd test`, `pdd lint --remote`, `pdd <PROMPT.md|STORY|.>`, or `pdd mcp`, only non-symlink files inside `runtime/` matching `upload_allowlist` can be packaged or uploaded, `runtime/data/menu.json` is included automatically via the virtual overlay without any root `pdd-source.json`, and `pdd-bindings.json` stays separate as a legacy migration file at the repository root. **Any symlink or path outside the configured `runtime` boundary stops the hosted run with exit `4` before any bytes leave the machine.**

## Parsing `pdd.json` runtime scoping

### `parse_runtime_upload_policy`

Reads the `"runtime"` section of `pdd.json` and returns the normalized policy `{ configured, root, upload_allowlist, include }`.

**Any unknown key, traversal segment, or malformed pattern inside `"runtime"` fails closed rather than falling back to unscoped uploads.**

```mermaid
flowchart TD
  A["Read pdd.json text"] --> B{"Valid JSON object?"}
  B -- No --> N1["Refuse invalid config"]
  B -- Yes --> C{"Has non-null runtime?"}
  C -- No --> D["Return unconfigured policy"]
  C -- Yes --> E{"Keys and entries valid?"}
  E -- No --> N1
  E -- Yes --> F["Return normalized policy"]
```

When `pdd.json` is absent, omits `"runtime"`, or sets `"runtime": null`, return `{ configured: false, root: null, upload_allowlist: null, include: null }`. When `pdd.json` on disk is a symlink, non-regular file, oversized (over `10 MiB`), or unreadable, the host fails closed with `runtime-config-unsafe` (exit `4`).

`configured` is `true` when `"root"` and/or `"upload_allowlist"` is set, and `false` when only `"include"` is set. That keeps standard repositories that only declare `runtime.include` unscoped while still injecting their extra files.

It says no with `runtime-config-invalid` in any of these cases:

- `config_json` is not valid JSON or its root is not a JSON object
- `"runtime"` is not a JSON object
- `"runtime"` contains any key other than `"root"`, `"upload_allowlist"`, and `"include"` (for example `"allowlist"` or `"uploadAllowlist"`)
- `"root"`, `"upload_allowlist"`, and `"include"` are all omitted or `null`
- `"root"` is not a non-empty safe repository-relative directory path (rejects whitespace padding, empty string, `"."`, `"./"`, leading `/` or `~`, Windows drive prefix like `C:`, `\`, control bytes, glob characters `*`, `?`, `[`, `]`, `{`, `}`, `:`, `$`, `%`, empty `//` segments, `.` or `..` segments, or `.git`/`.pdd` segments); valid values normalize to a single trailing `/` (for example `"runtime"` becomes `"runtime/"`)
- `"upload_allowlist"` is not a JSON array of strings (an empty array `[]` is valid and denies every path)
- any entry in `"upload_allowlist"` is empty, has leading or trailing whitespace, exceeds `256` characters, starts with `/` or `~`, has a Windows drive prefix, contains `\`, control bytes, `[`, `]`, `{`, `}`, `:`, `$`, or `%`, has a trailing `/` together with `*` or `?`, has an empty, `.`, `..`, `.git`, or `.pdd` segment, or uses more than `12` wildcards (`*`, `**`, `?`)
- `"include"` is not a JSON array of strings (an empty array `[]` is valid and explicitly includes zero extra files)
- any entry in `"include"` is empty, has leading or trailing whitespace, exceeds `256` characters, starts with `/` or `~`, has a Windows drive prefix, ends with `/`, contains `\`, control bytes, `*`, `?`, `[`, `]`, `{`, `}`, `:`, `$`, or `%`, has an empty, `.`, `..`, `.git`, or `.pdd` segment, is a protected upload path (secret path, `pdd-workspace.json`, `*.prompt.svg`, or `*.arch.svg`), or is `pdd-source.json`

Valid `upload_allowlist` and `include` arrays are deduplicated while keeping first-seen order.

For example: `{"runtime":{"root":"runtime","upload_allowlist":["runtime/prompts/**"]}}` returns `{ configured: true, root: "runtime/", upload_allowlist: ["runtime/prompts/**"], include: null }`, `{"runtime":{"include":["docs/shared-policy.md","data/menu.json"]}}` returns `{ configured: false, root: null, upload_allowlist: null, include: ["docs/shared-policy.md", "data/menu.json"] }`, and `{"runtime":{"allowlist":["runtime/**"]}}` says no with `runtime-config-invalid`.

## Resolving extra included files and legacy `pdd-source.json`

### `resolve_runtime_include`

Resolves the active list of extra included files from `policy.include` (`pdd.json`) and optional `legacy_source_json` (`pdd-source.json`), returning `{ include, source, warning }`.

**`pdd.json` `runtime.include` takes precedence over `pdd-source.json`, while existing `pdd-source.json` files remain readable with a soft deprecation warning.**

Check these cases in order:

1. When `policy.include` is not `null` and `legacy_source_json` is omitted or `null` → return `{ include: policy.include, source: "pdd.json", warning: null }`.
2. When `policy.include` is not `null` and `legacy_source_json` is present → ignore `legacy_source_json` and return `{ include: policy.include, source: "pdd.json", warning: "pdd-source.json is deprecated and ignored because pdd.json defines \"runtime.include\"; remove pdd-source.json." }`.
3. When `policy.include` is `null` and `legacy_source_json` is omitted or `null` → return `{ include: null, source: "none", warning: null }` (`pdd.json` stays optional with zero warnings).
4. When `policy.include` is `null` and `legacy_source_json` is present → parse `legacy_source_json` as a JSON object containing only `"include"` (a JSON array of exact repository-relative file paths; a single leading `./` is stripped for backward compatibility, while empty strings, leading `/` or `~`, Windows drive prefixes, trailing `/`, `\`, control bytes, empty/`//`/`.`/`..`/`.git`/`.pdd` segments, secret paths, `pdd-workspace.json`, `pdd-source.json`, `*.prompt.svg`, and `*.arch.svg` are refused with `runtime-config-invalid`), deduplicate in first-seen order, and return `{ include, source: "pdd-source.json", warning: "pdd-source.json is deprecated; move \"include\" into \"runtime.include\" in pdd.json and remove pdd-source.json." }`.

When reading `pdd-source.json` from disk, a symlink, non-regular file, oversized file (over `10 MiB`), or unreadable file fails closed with `runtime-config-unsafe` (exit `4`). Every path in the resolved `include` list must pass the no-symlink regular-file check (failing closed with `runtime-upload-symlink`, exit `4`, even when `policy.configured` is `false`). When `policy.configured` is `true`, every path in the resolved `include` list must also satisfy `allows_upload_path` (including any `pdd-workspace.json` intersection) or fail closed with `runtime-upload-outside-allowlist` (exit `4`) so `include` can never widen `runtime.root`, `runtime.upload_allowlist`, or `pdd-workspace.json`.

For example: a repository with only `pdd-source.json` containing `{"include":["docs/shared-policy.md"]}` resolves `{ include: ["docs/shared-policy.md"], source: "pdd-source.json", warning: "pdd-source.json is deprecated; move \"include\" into \"runtime.include\" in pdd.json and remove pdd-source.json." }`, while a repository with neither file resolves `{ include: null, source: "none", warning: null }`.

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
