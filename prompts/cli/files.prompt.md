# Authored files view

List every prompt, Story, and test that PDD reads and explain why any file is refused, without modifying files, signing in, or calling the interpreter. Emit a deterministic repository inventory for text and `--json` callers even when individual files fail validation.

## Dependencies

- [Runtime seam](runtime-seam.prompt.md#public-contract): required generation, verification, and testing context for all parsing, pairing, and refusal rules.

## Domain decisions

### Discovery, pairing, and fault isolation

- **Shared reader:** delegate discovery, prompt parsing, contract expansion, call closure, schema checks, and scenario preflight to Runtime seam across all eligible Git-visible prompts (including no-interface prompts) using default all-Story fixture-project exclusions and workspace limits.
- **Formats & isolation:** support plain Markdown prompts (`allowMissingInterfaces: true`, skipping `interface-missing`) and frontmatter `kind: native-only` alongside optional Runtime interface blocks. Report each bad prompt or test separately and keep going; keep error codes/reasons without printing source contents.
- **Pairing:** pair tests with Stories by the shared name rule (never trusting `story_path`). Pair prompts with tests via step `entry_path`, declared `entry_paths`, transitive interface call targets, and transitive `.prompt.md` links (`promptMarkdownTargets`) for plain prompts. Keep paths sorted and unique.

### Inventory JSON schema (`pdd.files.v1`)

| Field | Shape |
|---|---|
| `schema_version` | `"pdd.files.v1"` |
| `prompts` | Path-sorted: `path`, `has_interface` (`true` for 1 recognized block, `false` for none/multiple, `null` when source/ref failure stops reading), sorted `stories`/`tests`, resolver provenance `references`, deduplicated prompt hash/status/parse/schema `refusals` |
| `stories` | Path-sorted: `path`, `title` (`string` or `null`), matching `tests` (empty when untested) |
| `tests` | Path-sorted: `path`, conflict members `files`, name-rule owner `stories`, entry/call closure `prompts`, preflight `refusals` (source/ref failures become refusals without hiding other tests) |
| `orphans` | Shared discovery `{ path, line }` for test-folder JSON files with no Story (do not parse them) |
| `refusals` | Deduplicated prompt/test problems: `path` (affected file), `code`, `section`, `message`, optional `hint` |
| `warnings` | Shared discovery/preflight warnings (untested Stories, excluded fixture projects) |

- **Source errors & determinism:** caught source/reference failures use their code (or `source-unreadable`), section `source`, safe message, and affected path. Sort global `refusals` by `path`, `code`, `section`, `message`; omit timestamps and absolute repo paths. An empty repo returns empty arrays.

### CLI execution and output

- **Git root & failures:** resolve `cwd`'s Git root with a read-only Git command; outside Git, write one finite stderr diagnostic and return `2`. Root discovery/config failure writes its reason to stderr and returns its exit code (default `4`).
- **Output & exit:** print JSON + newline with `--json`, or text listing every prompt (`Prompt: <path>`, with `(native-only)` or `(unreadable)`), Story, test, orphan, refusal, and warning. Return `0` even with file refusals (inventory, not verdict); use injected stdout/stderr ports and exit `0` cleanly on `EPIPE` (e.g. piped to `head`).

## Operations

Module: `src/project-files.mjs`.

| Operation | Input | Output | Errors |
|---|---|---|---|
| `inspectProjectFiles` | `root` | `pdd.files.v1` JSON object | Discovery/config errors |
| `runProjectFiles` | `{ cwd = process.cwd(), json = false }`, `ports = {}` | Exit `0`, `2`, or failure code (default `4`) | Exit `2` or `4` |
