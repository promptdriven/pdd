# Autopilot workflow and playbook loader

Parses `WORKFLOW.md` YAML frontmatter without external npm dependencies, strictly validates Autopilot configuration, loads playbooks solely from trusted `origin/<base>` git blobs with bundled fallback, and safely ejects playbooks into a local checkout.

## Dependencies

- Node built-ins: `node:child_process`, `node:fs`, `node:path`, `node:url`.

## Domain decisions

The rules below reference inputs passed to `parseYamlFrontmatter`, `validateWorkflowConfig`, `unwrapEnvArgv`, `loadWorkflow`, `loadPlaybook`, and `ejectPlaybook`. All config, `hooks`, `metrics`, and `providers` reads use prototype-safe own-property checks.

```mermaid
flowchart TD
    Req["Load workflow or playbook"] --> Ref["Normalize and validate baseRef"]
    Ref --> Check{"Verify path prefixes in origin/base tree"}
    Check -->|"Symlink or non-blob"| Fail["Throw fail-closed error without fallback"]
    Check -->|"Absent path or ref"| Bundle["Load bundled fallback and set detected base"]
    Check -->|"Regular blob"| Blob["Read blob by OID via git cat-file"]
    Blob --> Validate["Parse frontmatter and validate schema"]
    Bundle --> Validate
    Validate --> Freeze["Return deeply frozen config"]
```

### Allowlisted playbooks and immutable protected paths

- **9 allowlisted `PLAYBOOK_NAMES`:** `WORKFLOW.md`, `BACKLOG-PLANNER.md`, `ISSUE-CLASSIFIER.md`, `ISSUE-BEEFER.md`, `SOLVE.md`, `BREAK-IT.md`, `REVIEW.md`, `LAND.md`, `INVESTIGATE.md`.
- **17 `IMMUTABLE_PROTECTED_PATHS` (always unioned/deduplicated into `protected_paths`):**
  - CI and ownership: `.github/workflows/**`, `.github/actions/**`, `CODEOWNERS`, `.github/CODEOWNERS`, `docs/CODEOWNERS`, `WORKFLOW.md`, `.pdd/autopilot/**`, `pdd.json`.
  - Build manifests: `package.json`, `pyproject.toml`, `Cargo.toml`, `go.mod`, `Gemfile`, `pom.xml`, `build.gradle`, `build.gradle.kts`, `Makefile`.

### Pure-JavaScript YAML frontmatter parser (`parseYamlFrontmatter`)

- Normalize CRLF and CR to LF; require line 1 to be `---`, close on a standalone `---` line, and require a root mapping.
- Split key-value lines on the first `:` followed by whitespace or end-of-line so unquoted colons like `pdd:autopilot` parse cleanly.
- Support quoted strings with standard escapes, booleans, finite numbers (normalizing `-0` to `0`), `null`/`~`, quote-aware inline flow arrays (preserving quoted commas like `"Read,Glob,Grep"` and empty elements `""`), inline flow maps, block arrays, nested maps, and quote-aware `#` comments.
- Cap nesting depth at `32` across block and flow parsers, throwing `WorkflowValidationError` (`code: "yaml_syntax"`), never `RangeError`.
- Fail closed on missing/unclosed `---`, `...` markers, root sequences/scalars, leading tabs, misaligned/over-indented lines, duplicate keys at any depth, unclosed quotes/brackets/braces, trailing commas/tokens, and prototype-pollution keys (`__proto__`, `constructor`, `prototype`).
- Also reject YAML anchors (`&`), aliases (`*`), tags (`!`), merge keys (`<<`), and unquoted values starting with `&`, `*`, `!`, `%`, `@`, backtick, `|`, `>`, or `-`/`?` followed by whitespace or end-of-line.

### Strict workflow schema validation (`validateWorkflowConfig`, `unwrapEnvArgv`)

- Accept only plain objects (prototype `Object.prototype` or `null`, rejecting `Date`, `Map`, `RegExp`, and custom prototypes) and deeply freeze the returned config.
- Accept only the **16 top-level keys** below; reject any unknown key at top level, in `hooks` (`after_create`, `before_remove`), in `metrics` (`timezone`, `day_start`, `window`), or in provider entries (`family`, `cmd`, `read_only_cmd`, `prompt_via`, `model`, `account_pool`):

| Key | Default | Allowed values and bounds |
|---|---|---|
| `mode` | `"observe"` (only when omitted) | `"observe"` or `"auto"` (never coerce invalid values) |
| `allow_same_family_in_observe` | `false` | boolean |
| `base` | repo default | Strict branch allowlist (`[A-Za-z0-9_][A-Za-z0-9._/+-]{0,199}`): no shell metacharacters, whitespace, controls, `@`, `HEAD`, `refs/...`, `..`, `//`, leading `-`, trailing `/` or `.`, `.hidden`/`*.lock` segments, or `origin/...` |
| `label` | configured label | non-empty text |
| `max_concurrent` | configured | integer `1`–`16` (`-0` normalized to `0`) |
| `max_turns` | configured | integer `1`–`100` |
| `timeout_minutes` | configured | integer `1`–`240` |
| `max_cost_usd` | configured | finite number `> 0` up to `500` |
| `max_repair_rounds` | configured | integer `0`–`5` |
| `verify_command` | optional | command text |
| `merge_strategy` | configured | `"merge-queue"`, `"squash"`, or `"merge"` |
| `trusted_users` | configured | list of valid GitHub logins |
| `protected_paths` | union with immutable 17 | repo-relative globs |
| `hooks` | optional | `{after_create?, before_remove?}` |
| `metrics` | `{timezone: "", day_start: "", window: ""}` | Optional; when present validates `timezone` via `Intl.DateTimeFormat`, `day_start` as 24-hour `HH:MM`, and `window` as `today`, `yesterday`, `<N>h` (`1`–`8760`), or `<N>d` (`1`–`365`) |
| `providers` | configured | `default`, optional `reviewer`, and provider records with identifier-safe non-empty `account_pool` |

- Allow `""` in `argv[1..]` while requiring non-empty `argv[0]`. When `prompt_via` is `"file"`, forbid `{prompt_file}` in `argv[0]` and require it in `argv[1..]` for both `cmd` and `read_only_cmd`.
- **`unwrapEnvArgv`:** Unwrap chained leading `env` wrappers (GNU/BSD long and short flags, `-S`/`--split-string` up to `16` splits, `name=value`) into `{exe, effectiveArgv, cmdStart}` (normalizing `\` to `/`, stripping `.exe`/`.cmd`/`.bat`, rejecting missing `exe` or `{prompt_file}` in `effectiveArgv[0]`).
- When provider name or unwrapped `exe` is `agy` (case-insensitive), reject `--mode plan` (`--mode` + `plan` or `--mode=plan`) combined with `--disable-slash-commands` (exact or `=...`).

### Trusted `origin/<base>` loading and local eject

- **Default branch detection:** When `baseRef` is omitted on a real git repo (no injected `gitExec`), detect default `origin` branch via `git symbolic-ref --short refs/remotes/origin/HEAD` (falling back to `origin/main`, `origin/master`, else `"main"`). When falling back to bundled `WORKFLOW.md` without explicit `baseRef`, set `config.base` to that detected branch.
- **Trusted git reads:** Strip at most one leading `origin/` from `baseRef`, apply strict branch allowlist validation, and read exclusively from `origin/<base>:<repoPath>` (never PR branches or working tree).
  - On real git repos, inspect every path prefix (`.pdd`, `.pdd/autopilot`, leaf file) via `git ls-tree --full-tree -z <trustedRef> -- <prefix>` and read verified `100644`/`100755` blobs by OID (`git cat-file blob <oid>`).
  - Fail closed on git symlinks (`120000`, `code: "symlink_rejected"`) and non-blobs (`040000` tree or `160000` submodule, `code: "untrusted_load_error"`).
  - Custom `gitExec` stubs keep `show`-first compatibility (`null`/omitted falls back in one call) while running non-strict `ls-tree` checks when content is returned.
  - Fall back to bundled `src/autopilot/playbooks/` only when `gitExec` returns `null`/omitted, `err.notFound: true`, or real git (non-`ENOENT`) reports absent path, ref (`not a valid object name`), or repo.
  - Missing `cwd`, missing `git` (`ENOENT`), corrupted objects (`bad object`), committed symlinks, and invalid `origin/<base>:WORKFLOW.md` fail closed without fallback.
- **`ejectPlaybook`:** Accept only `PLAYBOOK_NAMES`, resolve `realpathSync(cwd)` first, verify every in-repo segment with `lstatSync` and `O_NOFOLLOW`, reject symlinks (`symlink_rejected`) even when `force: true`, refuse overwrites (`file_exists`) unless `force: true`, and never push.

## Operations

Export `PLAYBOOK_NAMES`, `IMMUTABLE_PROTECTED_PATHS`, `WorkflowValidationError`, `unwrapEnvArgv`, `parseYamlFrontmatter`, `validateWorkflowConfig`, `loadWorkflow`, `loadPlaybook`, and `ejectPlaybook` from `src/autopilot/workflow-loader.mjs`.

| Operation | Input | Output | Error codes |
|---|---|---|---|
| `unwrapEnvArgv` | `argv` (list of text), optional `field` | `{exe, effectiveArgv, cmdStart}` | `WorkflowValidationError` |
| `parseYamlFrontmatter` | `markdownText` (text) | `{frontmatter, body}` | `yaml_syntax` |
| `validateWorkflowConfig` | `rawConfig` (plain object) | Deeply frozen workflow config | `WorkflowValidationError` |
| `loadWorkflow` | Optional `{cwd, baseRef, gitExec}` | `{config, body, source, sourceRef, raw}` | `symlink_rejected`, `untrusted_load_error`, `WorkflowValidationError` |
| `loadPlaybook` | `name` (text), optional `{cwd, baseRef, gitExec}` | `{name, content, source, sourceRef}` | `invalid_playbook_name`, `symlink_rejected`, `untrusted_load_error` |
| `ejectPlaybook` | `name` (text), optional `{cwd, force}` (`force` default `false`) | `{writtenPath, overwritten}` | `invalid_playbook_name`, `symlink_rejected`, `file_exists` |
