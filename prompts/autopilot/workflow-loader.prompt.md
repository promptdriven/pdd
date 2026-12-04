# Autopilot workflow and playbook loader

Own `src/autopilot/workflow-loader.mjs`. It provides the pure-JavaScript
fail-closed YAML frontmatter parser, strict workflow configuration validator,
trusted `origin/<base>` playbook loader, and safe local playbook eject helper
for Autopilot with zero external npm dependencies.

## Domain decisions

- **Allowlisted playbooks and immutable protected paths.** Exactly nine bundled
  playbooks are recognized: `WORKFLOW.md`, `BACKLOG-PLANNER.md`,
  `ISSUE-CLASSIFIER.md`, `ISSUE-BEEFER.md`, `SOLVE.md`, `BREAK-IT.md`,
  `REVIEW.md`, `LAND.md`, and `INVESTIGATE.md`. Seventeen immutable protected
  path patterns (`.github/workflows/**`, `.github/actions/**`, `CODEOWNERS`,
  `.github/CODEOWNERS`, `docs/CODEOWNERS`, `WORKFLOW.md`, `.pdd/autopilot/**`,
  `pdd.json`, `package.json`, `pyproject.toml`, `Cargo.toml`, `go.mod`,
  `Gemfile`, `pom.xml`, `build.gradle`, `build.gradle.kts`, `Makefile`) are
  always unioned and deduplicated into `protected_paths`.
- **Fail-closed pure-JavaScript YAML frontmatter parser.** Frontmatter must
  begin on line 1 with `---` and end on a standalone `---` line after
  normalizing `\r\n` and `\r` to `\n`. The root document must be a mapping.
  Key-value lines split on the first `:` followed by whitespace or end of line
  so unquoted colons like `pdd:autopilot` parse cleanly. Supports quoted
  strings with standard escapes, booleans (`true`/`false`), finite numbers
  (normalizing `-0` to `0`), `null`/`~`, quote-aware inline flow arrays
  (preserving quoted commas like `"Read,Glob,Grep"` and empty elements `""`),
  inline flow maps, block arrays, nested maps, and quote-aware `#` comments.
  Caps nesting depth at 32 across block and flow parsers (throwing
  `WorkflowValidationError`, never `RangeError`). Fails closed on missing or
  unclosed `---`, `...` markers, root sequences or scalars, leading tabs,
  over-indentation or misaligned indentation, duplicate keys at any nesting
  level, unclosed quotes/brackets/braces, trailing commas or trailing tokens,
  anchors (`&`), aliases (`*`), tags (`!`), merge keys (`<<`), any unquoted
  value starting with `&`, `*`, `!`, `%`, `@`, `` ` ``, `|`, `>`, or `-`/`?`
  followed by whitespace or end of line, and prototype-pollution keys
  (`__proto__`, `constructor`, `prototype`).
- **Strict workflow schema validation.** Accepts only plain objects whose
  prototype is `Object.prototype` or `null` (rejecting custom prototypes,
  `Date`, `Map`, and `RegExp`) and reads all config, `hooks`, and `providers`
  fields exclusively via own properties (`Object.hasOwn`). Accepts only 20
  top-level keys: `mode`, `allow_same_family_in_observe`, `base`, `label`,
  `require_label`, `exclude_labels`, `max_concurrent`, `max_triage_per_tick`,
  `max_turns`, `timeout_minutes`, `max_cost_usd`, `max_repair_rounds`,
  `verify_command`, `merge_strategy`, `trusted_users`, `protected_paths`,
  `hooks`, `metrics`, `resources`, and `providers`. Rejects unknown keys
  at top level, in `hooks` (`after_create`, `before_remove`), in optional
  `metrics` (`timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope`), in optional `resources`
  (`profile`, `max_parallel`, `min_free_ram_gb`, `min_free_disk_gb`,
  `max_cpu_load`, `quota_backoff_ms`), and in provider entries
  (`family`, `cmd`, `read_only_cmd`, `prompt_via`, `model`, `account_pool`). Known kind names determine their family as defined by the [provider contract](providers.prompt.md). Generic entries supply their family.
  When `metrics` is omitted, defaults to `{ timezone: '', day_start: '', window: '' }`;
  when present, validates non-empty `timezone` via `Intl.DateTimeFormat`,
  non-empty `day_start` as 24-hour `HH:MM`, non-empty `window` as
  `today`, `yesterday`, `<N>h` (`1..8760`), `<N>d` (`1..365`), or `<N>w` (`1..52`),
  optional `days` as int `1..365`, optional `weeks` as int `1..52`,
  optional `by` as `'day'` or `'week'`, and optional `scope` as `'autopilot'` or `'all'`.
  Defaults `mode` to `'observe'` only when omitted (never coerces invalid
  values), defaults `allow_same_family_in_observe` to `false`, defaults
  `require_label` to `false` (must be boolean when set), defaults
  `exclude_labels` to `[]` (array of non-empty trimmed control-free label
  strings, deduplicated preserving order), defaults `max_triage_per_tick` to
  `10` (int `1..50`), enforces numeric bounds (normalizing `-0` to `0`:
  `max_concurrent` 1..16, `max_turns` 1..100, `timeout_minutes` 1..240,
  `max_cost_usd` >0..500, `max_repair_rounds` 0..5),
  validates git branch names via a strict positive allowlist
  (`/^[A-Za-z0-9_][A-Za-z0-9._/+-]{0,199}$/`, rejecting shell metacharacters,
  whitespace, control bytes, `@`, `HEAD`, `refs/...`, `..`, `//`, leading `-`,
  trailing `/` or `.`, `.hidden`/`*.lock` segments, and `origin/...` on `base`),
  GitHub logins, repo-relative globs, identifier-safe non-empty
  `account_pool`, and `providers.default` / optional `providers.reviewer`.
  Allows `""` in `argv[1..]` while requiring non-empty `argv[0]`. When
  `prompt_via` is `'file'`, forbids `{prompt_file}` in `argv[0]` and requires
  it in `argv[1..]` for both `cmd` and `read_only_cmd`. Unwraps leading `env`
  wrappers via exported `unwrapEnvArgv` (chained `env`, GNU/BSD long and short
  flags, `-S`/`--split-string` `<= 16` splits, `name=value`) into
  `{ exe, effectiveArgv, cmdStart }` (shared with `providers.mjs` and
  `cli-and-ledger.mjs`), normalizing `\` to `/`, stripping `.exe`/`.cmd`/`.bat`,
  and rejecting missing `exe` or `{prompt_file}` in `effectiveArgv[0]`. For provider or unwrapped `exe` `agy`, checks
  `effectiveArgv` case-insensitively and rejects `--mode plan` (`--mode` +
  `plan` or `--mode=plan`) combined with `--disable-slash-commands` (exact or
  `=...`). Deeply freezes returned config.
- **Trusted `origin/<base>` loading.** When `baseRef` is omitted on a real git
  repository (`!gitExec`), auto-detects the repository's default `origin`
  branch via `git symbolic-ref --short refs/remotes/origin/HEAD` (falling back
  to `origin/main`, then `origin/master`, else `'main'`); if falling back to
  bundled `WORKFLOW.md` without an explicit `baseRef`, sets `config.base` to
  that detected branch so `master`/`develop` repos work out of the box.
  Normalizes `baseRef` by stripping at most one leading `origin/` and enforcing
  strict allowlist branch validation (rejecting shell metacharacters, `@`,
  `HEAD`, `refs/...`), then reads strictly from `origin/<base>:<repoPath>`,
  never from PR branches or dirty working trees. On real git repositories
  (`!gitExec`), verifies every path prefix (`.pdd`, `.pdd/autopilot`, leaf
  file) via `git ls-tree --full-tree -z <trustedRef> -- <prefix>`, failing
  closed on committed git symlinks (`120000`, `code: 'symlink_rejected'`) and
  non-regular targets (`040000` tree, `160000` submodule, `code:
  'untrusted_load_error'`), then reads the verified regular blob
  (`100644`/`100755`) by OID (`git cat-file blob <oid>`). Custom `gitExec`
  stubs preserve `show`-first compatibility (`null`/`undefined` falls back in
  one call) while running non-strict `ls-tree` verification when content is
  returned. Falls back to bundled `src/autopilot/playbooks/` only when
  `gitExec` returns `null`/`undefined`, `err.notFound === true`, or real `git`
  (`err.code !== 'ENOENT'`) reports an absent path, ref (`not a valid object
  name`), or repository. Missing `cwd`, missing `git` (`ENOENT`), corrupted
  objects (`bad object`), committed symlinks, and invalid `origin/<base>:WORKFLOW.md`
  all fail closed without fallback.
- **Safe local eject.** `ejectPlaybook` accepts only allowlisted
  `PLAYBOOK_NAMES`, resolves `realpathSync(cwd)` first, verifies every in-repo
  segment with `lstatSync` and `O_NOFOLLOW`, rejects symlinks even when `force`
  is `true`, refuses overwrites unless `force` is `true`, and never pushes.

| Operation | Trusted source / guard | On invalid input or violation |
|---|---|---|
| `parseYamlFrontmatter` | Strict line-1 `---` YAML mapping | Throws `WorkflowValidationError` (`code: 'yaml_syntax'`) |
| `validateWorkflowConfig` | Exact 20-key allowlist + `agy` guard + deep freeze | Throws `WorkflowValidationError` with `code` and `field` |
| `loadWorkflow` | `origin/<base>:WORKFLOW.md` (`ls-tree` + OID) then bundled | Corrupt/symlink `origin/<base>` fails closed; ignores working tree |
| `loadPlaybook` | Allowlisted `origin/<base>:.pdd/autopilot/<NAME>` (`ls-tree` + OID) | Rejects unknown names/traversal (`invalid_playbook_name`) & git symlinks (`symlink_rejected`) |
| `ejectPlaybook` | `realpathSync(cwd)` + `lstatSync` + `O_NOFOLLOW` | Rejects symlinks (`symlink_rejected`) and overwrites (`file_exists`) |

## Public contract

- `PLAYBOOK_NAMES` — frozen array of the 9 bundled playbook filenames.
- `IMMUTABLE_PROTECTED_PATHS` — frozen array of the 17 mandatory polyglot protected path globs.
- `WorkflowValidationError` — `Error` subclass exposing `code` and `field`.
- `unwrapEnvArgv(argv, field?) -> { exe: string, effectiveArgv: string[], cmdStart: number }`
- `parseYamlFrontmatter(markdownText) -> { frontmatter: object, body: string }`
- `validateWorkflowConfig(rawConfig) -> frozen config object`
- `loadWorkflow({ cwd, baseRef, gitExec }?) -> { config, body, source, sourceRef, raw }`
- `loadPlaybook(name, { cwd, baseRef, gitExec }?) -> { name, content, source, sourceRef }`
- `ejectPlaybook(name, { cwd, force = false }?) -> { writtenPath, overwritten }`

## Dependencies

- Node built-ins: `node:child_process`, `node:fs`, `node:path`, `node:url`.

## Native trusted loading

Resolve trusted content by the full `refs/remotes/origin/<base>` ref with Git replacement objects disabled. Keep the short origin ref in human-facing provenance. Ignore worktree files and local refs with a similar name. A missing file uses the bundled observe workflow. The Rust port recognizes the next-generation workflow settings and reports invalid field names without enabling the stages that consume these settings in later ports. The immutable protected paths include the common dependency manifests for Node, Python, Rust, Go, Java and Ruby. The bundled Codex builder uses `codex exec --dangerously-bypass-approvals-and-sandbox` so it can commit through a linked worktree’s Git directory. Trusted provider overrides still apply.

In native workflow resource overrides, `personal` selects the same preset as the legacy `laptop` profile.

The native schema drops repository-provided protected globs, batch caps and extra read-only access. Ignore the legacy keys `protected_paths`, `max_batch_size` and `deeper_context` when reading existing workflows. The port keeps immutable merge-gate globs until that gate is migrated separately. Operator edits from [machine settings](./rust-machine-config.prompt.md#advanced-settings) only change the local workflow. Native validation retains `mode`, `prompt_space_handoff`, `pr_style`, nullable `max_open_prs`, `appears_twice_action` and `max_repair_rounds` with their documented values.
