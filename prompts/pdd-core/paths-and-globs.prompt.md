# Canonical paths, linear glob matching, and shared policy primitives

Own `crates/pdd-core/src/core/paths.rs` and `crates/pdd-core/src/core/glob.rs`. Provide the single source of truth for repository-relative path canonicalization, CLI path resolution, secret/test/production-surface classification, linear-time glob matching, child environment scrubbing, default Git base-ref precedence, and 4-part agent-teaching diagnostic formatting across `pdd-core`. Pure module: zero filesystem I/O, zero subprocesses, zero network or AI calls.

## Domain decisions

- **Canonical repository-relative paths (`canonical_repo_path`):**
  - Accept only non-empty UTF-8 strings of length `<= 1,000` bytes containing `/` separators, with no leading `/`, no Windows drive prefix (e.g. `C:`), no backslash `\`, no ASCII control bytes (`0x00..=0x1f`, `0x7f`), no empty segments (`//` or trailing `/`), no `.` or `..` segments, and no `.git` segment in any ASCII casing (`.git`, `.GIT`, `.Git`).
  - Return the exact validated canonical path string or a structured `PathError` (`empty`, `too-long`, `absolute`, `backslash`, `control-char`, `invalid-segment`, `dot-git-segment`).
- **Explicit user path resolution (`resolve_user_path`):**
  - Given `cwd_rel` (canonical relative directory inside the Git root, or `""` at root) and raw `typed` argument, normalize `./` and relative segments strictly in memory (rejecting empty, `> 1,000` chars, `\`, control chars, absolute paths outside root, any `..` escaping above repo root, or any `.git` segment in any casing).
  - On refusal, return exact diagnostic `"<typed> is not a file path inside this repository."` (caller maps to stderr + exit code `2`).
- **Path classification predicates (single authority — never duplicated):**

| Predicate | Matches | Excludes / Notes |
| --- | --- | --- |
| `is_secret_path(path)` | Basename `.env`, `.env.*`, `credentials*`, `.aws-credentials`, `*.pem`, `*.key`, `id_rsa*`, `id_ed25519*`, `.npmrc`, `.netrc`, `.git-credentials` (ASCII case-insensitive) | Non-canonical paths return `true` (fail-closed) |
| `is_test_owned_path(path)` | Canonical non-`.prompt.md` path containing a `test`, `tests`, `__tests__`, or `test`/`tests` with an underscore/hyphen alphanumeric suffix (for example `tests_py` or `test-e2e`) directory segment, OR basename matching `*.test.*`, `*.spec.*`, `test_*.*`, `*_test.*` (case-insensitive) | `.prompt.md` files return `false` |
| `is_test_prompt_path(path)` | Canonical `.prompt.md` path under `prompts/(test\|tests\|__tests__)/`, basename `*.test.prompt.md` or `*.spec.prompt.md`, or inside `(test\|tests\|__tests__)/` | Excludes `(test\|tests\|__tests__)/fixtures/` |
| `is_production_surface_file(path)` | Canonical repo files representing shippable product or build/CI behavior (`.ui.svg`, `.github/workflows/**`, `Cargo.toml`, `Cargo.lock`, `package.json`, `requirements.txt`, `CMakeLists.txt`, `crates/pdd-core/src/docs/**`, source code) | Excludes `is_test_owned_path`, `docs/`, `prompts/`, `user_stories/`, `pdd/stories/`, `contracts/`, `*.prompt.md`, `*.md`, `*.mdx`, root `README*`/`CHANGELOG*`/`LICENSE*`/`AGENTS.md`/`CLAUDE.md`, `pdd*.json`, `__pycache__/`, `.pytest_cache/`, `node_modules/`, `target/`, `*.pyc`, `*.pyo`, `.DS_Store` |
| `is_implicit_unowned_excluded(path, ignore_globs)` | Non-product files excluded from `update` implicit `unowned[]`: `is_test_owned_path`, `docs/**`, `doc/**`, `user_stories/**`, `prompts/**`, `fixtures/**`, `examples/**`, `.github/**`, `.pdd/**`, dotfiles/dot-dirs (any segment starting with `.`), manifests/lockfiles/configs (`Cargo.toml`, `Cargo.lock`, `package.json`, `package-lock.json`, `pnpm-lock.yaml`, `yarn.lock`, `tsconfig*.json`, `pdd*.json`, `*.toml`, `*.yaml`, `*.yml`, `*.ini`, `*.cfg`, `Makefile`, `Dockerfile`), non-code doc/data/asset extensions (`.md`, `.mdx`, `.txt`, `.json`, `.svg`, `.png`, `.jpg`, `.jpeg`, `.gif`, `.ico`, `.pdf`, `.lock`, `.csv`), or any matching `ignore_globs` | Explicit `FILE...` queries bypass this filter |

- **Linear-time glob matcher (`compile_glob_matcher` / `matches_glob`):**
  - Strictly `O(P * S)` dynamic programming over path segments and characters with **zero regex compilation** (ReDoS-proof).
  - Bounds: reject empty patterns, length `> 256` chars, `\` separators, control chars, or `> 12` wildcard tokens (`MAX_GLOB_WILDCARDS = 12`) with `GlobError`.
  - Semantics: `**` matches zero or more whole path segments; `*` matches zero or more non-`/` characters within a single segment; `?` matches any single non-`/` character; all other characters match literally.
- **Child environment scrubbing (`scrub_child_env`):**
  - Deterministically strip inherited virtualenv, Node runner, and credential/session environment variables before spawning child test or build commands: exact keys `VIRTUAL_ENV`, `PYTHONHOME`, `NODE_OPTIONS`, `NODE_TEST_CONTEXT`, `CLAUDECODE`, `CLAUDE_CONFIG_DIR`, `CLAUDE_PID`, `SSH_AUTH_SOCK`, `SSH_AGENT_PID`, `GPG_AGENT_INFO`, `NPM_TOKEN`; prefixes `GH_`, `GITHUB_`, `CLAUDE_CODE_`, `ANTHROPIC_`, `OPENAI_`, `CODEX_`, `GEMINI_`, `GOOGLE_`, `ANTIGRAVITY_`, `HERDR_`, `PDD_`, `AWS_`; suffixes `_TOKEN`, `_SECRET`, `_API_KEY`, `_PASSWORD` (ASCII case-insensitive key matching). Preserve all other env pairs in input order.
- **Default Git base-ref precedence (`resolve_default_base_ref`):**
  - Given available local Git refs, choose the first match in strict order: `origin/HEAD`, `origin/main`, `origin/master`, `main`, `master`; return `null` when none exist.
- **4-part agent-teaching diagnostic (`format_teaching_diagnostic`):**
  - Format `severity` (`"error"` -> `Error`, `"warn"` -> `Warning`), `category`, `path`, `line` (`>= 1`), `code`, `invariant`, `fix`, `rerun` as:
    `<Error|Warning>: <category>: <path>:<line> [<code>] <invariant>. Fix: <fix>. Rerun: \`<rerun>\`.`

## Public contract

- `canonical_repo_path({ raw }) -> { ok: boolean, path: string | null, error: string | null }`
- `resolve_user_path({ cwd_rel, typed }) -> { ok: boolean, path: string | null, error: string | null }`
- `matches_glob({ pattern, path }) -> { ok: boolean, matched: boolean, error: string | null }`
- `scrub_child_env({ env }) -> { env: { key: string, value: string }[] }`
- `classify_path({ path, ignore_globs }) -> { canonical: boolean, is_secret: boolean, is_test_owned: boolean, is_test_prompt: boolean, is_production_surface: boolean, is_implicit_unowned_excluded: boolean }`
- `resolve_default_base_ref({ refs }) -> { base_ref: string | null }`
- `format_teaching_diagnostic({ severity, category, path, line, code, invariant, fix, rerun }) -> { formatted: string }`

## Dependencies

None.
