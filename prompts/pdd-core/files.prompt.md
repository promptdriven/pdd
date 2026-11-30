# Authored files inventory (`pdd-core files`)

Own `crates/pdd-core/src/core/files.rs`. Export `inspectProjectFiles` and `runProjectFiles` so developers and build scripts can list every Git-visible prompt, Story, paired test, orphan test, warning, and preflight refusal offline with zero writes, zero network calls, and zero AI calls.

## Domain decisions

- **Native discovery delegation:** use the shared discovery and preflight rules in [Discovery and scenario preflight](discovery.prompt.md) (wired through the injected `preflight.*` ports in scenarios and directly to `crates/pdd-core/src/core/discovery.rs` / `crates/pdd-core/src/core/scenario_preflight.rs` in native Rust). Never duplicate filename pairing, frontmatter parsing, or scenario preflight logic here.
- **Plain-Markdown & `native-only` prompt support:** inspect all sorted Git-visible `*.prompt.md` files (`discoveryVisible`), excluding `fixtures/` project trees. Plain Markdown prompts without embedded `Runtime interface` blocks are valid (`has_interface: false`, zero `interface-missing` refusal). Set `has_interface` to `true` for 1 valid embedded interface block, `false` for 0 or multiple, and `null` when the prompt is unreadable. Set `native_only` to `true` when YAML frontmatter declares `kind: native-only` (or an embedded interface declares `"kind": "native-only"`), else `false`.
- **Per-file failure isolation:** isolate any unreadable or malformed prompt or test into `{ path, code, section, message, hint? }` without printing raw prompt source contents; continue inspecting all independent prompts and tests, and still exit `0`.
- **Story/test pairing & transitive prompt closure:** pair tests with Stories strictly by the shared filename rule (`test.storyPaths`), never trusting raw `story_path` alone. For each prompt, populate `references[]` with its sorted deduplicated direct relative targets from `## Dependencies` (plus embedded `interface.calls[].target` if present). For each paired test, build `prompts[]` transitively starting from `entry_paths[]` (from scenario preflight), following embedded `interface.calls[].target` and relative `.prompt.md` links under `## Dependencies` (`promptMarkdownTargets`) restricted to Git-visible prompts. Keep every path list sorted ascending and deduplicated.
- **Deterministic machine-independent JSON (`pdd.files.v1`):** sort global deduplicated `refusals[]` by `(path, code, section, message)`. Emit **zero** timestamps and **zero** absolute repository paths inside `pdd.files.v1` JSON. An empty repository returns empty arrays.
- **Git root & exit codes (`runProjectFiles`):** resolve canonical Git root via `repo.resolveRoot` BEFORE inspecting files; outside a Git repository write `"pdd files works in a Git repository.\n"` to stderr and exit `2`. Root discovery or workspace config failure writes `<error>\n` to stderr and exits `4`. Handle `EPIPE` on stdout silently with exit `0`.

| Condition | Output stream | Exit code |
| --- | --- | --- |
| Inside Git repo (`json: true`) | One-line `pdd.files.v1` JSON + `\n` on `stdout` | `0` |
| Inside Git repo (`json: false`) | `Prompt:` / `Story:` / `Test:` / orphan / refusal / warning lines on `stdout` | `0` |
| Per-file unreadable prompt or scenario refusal | Recorded in `refusals[]` / text output (never raw prompt source) | `0` |
| `EPIPE` on `stdout` | Silent stop, empty `stderr` | `0` |
| Outside a Git repository | `stderr`: `"pdd files works in a Git repository.\n"` | `2` |
| Root discovery or workspace config failure | `stderr`: `<error>\n` | `4` |

- **Human text output lines (when `json: false`):**
  - Per prompt: `Prompt: <path>` plus ` (unreadable)` when unreadable or ` (native-only)` when `native_only` is `true`.
  - Per Story: `Story: <path>; tests: <comma-space-joined tests or "none">`.
  - Per test: `Test: <comma-space-joined files>; Stories: <comma-space-joined stories>; prompts: <comma-space-joined prompts>`.
  - Per orphan: `<orphan.line>`.
  - Per refusal: `<path>: <code> <section> <message>`.
  - Per warning: `<warning>`.

## Public contract

- `inspectProjectFiles({ root }) -> ProjectFilesView`:
  - `schema_version`: `"pdd.files.v1"`
  - `prompts`: `{ path: string, has_interface: boolean | null, native_only: boolean, stories: string[], tests: string[], references: string[], refusals: Refusal[] }[]`
  - `stories`: `{ path: string, title: string | null, tests: string[] }[]`
  - `tests`: `{ path: string, files: string[], stories: string[], prompts: string[], refusals: Refusal[] }[]`
  - `orphans`: `{ path: string, line: string }[]`
  - `refusals`: `{ path: string, code: string, section: string, message: string }[]`
  - `warnings`: `string[]`
- `runProjectFiles({ cwd, json }) -> { exit_code: 0 | 2 | 4, stdout: string, stderr: string }`:
  - Uses injected read ports `repo.resolveRoot`, `preflight.findTests`, `preflight.readPrompt`, `preflight.promptMarkdownTargets`, `preflight.promptRefusal`, `preflight.promptSchemaRefusals`, and `preflight.preflight`.

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`.
- [Discovery and scenario preflight](discovery.prompt.md): `match_tests`, `parse_prompt_metadata`, `preflight_scenario_json`.

## Moving-target parity notes

- `prompts[].references` lists only resolved `$contract` references declared inside a `pdd-interface` block (empty `[]` for plain-prose prompts), matching living `pdd`.
- Validate embedded `Runtime interface` blocks for valid approval `status` (`draft` or `approved`), current `prose_sha256` (SHA-256 of prompt text with the Runtime interface block removed), and required `limits` object, propagating reachable prompt refusals onto paired tests (with `section: "steps[i]"` and 1-based `step` for direct step entry paths, or `section: "interface"` for transitive dependencies).
- Emit offline size and closure advisories in `warnings`: oversized prompt (>500 / >1000 prose lines), oversized Story (>15 scenario steps or >1000 raw lines), and large Story closure (>6 reachable prompts or >48 KiB of referenced contract files).
- Nested fixture projects under `test/fixtures/<project>/` are excluded ONLY when the nested project contains both `user_stories/` and `tests/` subdirectories; excluded projects emit `Warning: skipped nested fixture project <path>.`.
