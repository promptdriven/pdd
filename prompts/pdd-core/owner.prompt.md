# File owner lookup (`pdd-core owner`)

Own `crates/pdd-core/src/core/owner.rs`. Answer which `.prompt.md` file(s) own each queried repository path using local Git-visible files only (zero network, auth, or AI calls). Expose both pure ownership/header/hash evaluators (`resolveOwners`, `header_entries`, `prompt_header_hash`, `header_hash_state`, `prompt_claims`, `find_test_prompt_violations`) and the CLI handler (`runOwner`).

## Domain decisions

- **Explicit ownership only (`binding` and `header`):**
  - Only explicit entries in Git-visible regular non-symlink repo-root `pdd-bindings.json` (`"schema_version": "pdd.bindings.v1"`, `"modules": [{ "module": string, "prompt"?: string }]`, capped at `65,536` bytes — native reader reads up to `65,537` bytes to fail-closed on truncation) and top-of-file ownership headers (`header`) populate `owner`, `owners`, and `source`.
  - Advisory hints — opening-sentence prose mentions (`prompt_claims`: first sentence of opening paragraph after optional frontmatter and `# ` title, inside first `64 KiB`, excluding `.prompt.md` targets) and mirrored path/stem matches (excluding tests, `fixtures/`, `examples/`, `user_stories/`, `docs/`, `.github/`, dotfiles, manifests/configs, and non-code extensions) — **NEVER** populate `owner`, `owners`, or `source` and **NEVER** set `certain: false`. When a file has no explicit owner and both `bindings` and `head` were readable, include the hint only in `note` (e.g. `named only in the opening sentence of <prompt>; add a // Prompt: header or a pdd-bindings.json entry` or `matched by path/file name to <prompt>; add a // Prompt: header or a pdd-bindings.json entry`).
  - Deduplicated `owners`: `binding` prompts first, then `header` prompts in line order. `owner = owners[0] ?? null`. `source = "binding"` when `owners[0]` comes from `pdd-bindings.json` (or when a binding lists the module with no prompt), `"header"` when `owners[0]` comes from a header, else `null`.
  - `certain` is `false` **only** when:
    1. any resolved owner prompt is absent from Git-visible `allPaths` (`note`: `names <prompt>, which is not a Git-visible prompt`);
    2. `owners` is empty and `pdd-bindings.json` is unreadable, malformed JSON, wrong schema, or oversized (`> 65,536` bytes) (`note`: `pdd-bindings.json could not be read, so a binding may be missing`);
    3. the file has no binding prompt and its file head could not be read (`note`: `the file could not be read, so a header may be missing`).
- **Top-of-file (first 4,096 UTF-8 bytes) header parser:**
  - Inspect complete lines strictly within the first `4,096` UTF-8 bytes; when total byte length exceeds `4,096`, drop the final potentially cut line. Skip any line `> 1,100` chars.
  - When line 1 is `---`, scan YAML frontmatter until closing `---` for `prompt: <path>.prompt.md`.
  - Track Markdown fenced code blocks by exact opening delimiter character (`` ` `` or `~`) and length (`>= 3`), closing ONLY on a line starting (after up to 3 spaces) with the same delimiter character of length `>=` opening length followed only by optional whitespace. Nested fences never close early and doc examples never claim ownership.
  - Match `Prompt: <path>.prompt.md` inside comment prefixes (`//`, `#`, `--`, `;`, `/*`, `*`, `<!--`, `{/*`, `"""`, `'''`), OR legacy `Generated from <path>.prompt.md` (bare or inside those prefixes), with optional legacy `(sha256: <64-hex>)` or `sha256=<64-hex>` and optional trailing `.` and closing comment delimiter (`*/}`, `*/`, `-->`, `"""`, `'''`), using strictly linear-time parsing.
  - Validate every extracted prompt path with `canonical_repo_path` (drop non-canonical paths); deduplicate by prompt path keeping first occurrence in line order.
- **Legacy SHA-256 hash helpers (for `update` parity):**
  - `prompt_header_hash(content)`: SHA-256 hex of prompt content after stripping approval metadata (`status`, `prose_sha256`) and canonicalizing JSON in valid embedded `Runtime interface` blocks.
  - `header_hash_state(hash, prompt_content)`: returns `{ expected, state: "unknown" | "none" | "current" | "stale", legacy: boolean }` (`legacy: true` when `hash` matches raw whole-file SHA-256 instead of `prompt_header_hash`).
- **CLI behavior (`runOwner`) & misplaced test-prompt rules:**
  - Require at least 1 `PATH` argument (missing args -> stderr usage error, exit `2`).
  - Resolve canonical Git root via `repo.resolveRoot` (outside Git -> stderr `"pdd owner works inside a Git repository.\n"`, exit `2`).
  - Validate every `PATH` via `resolve_user_path` BEFORE calling `git.files` or reading files (escaping/non-canonical -> stderr `"<typed> is not a file path inside this repository.\n"`, exit `2`).
  - Querying a path matching `is_test_prompt_path` OR a file explicitly owned by a test prompt writes `"Error: misplaced test prompt: ..."` to stderr and exits `1`.
  - An ordinary production prompt explicitly owning a test file (`is_test_owned_path`) writes non-blocking `"Warning: misplaced prompt owner: ..."` to stderr and exits `0`.

| Case in `runOwner` | `owner` / `certain` | `stderr` | Exit code |
| --- | --- | --- | --- |
| Explicit `binding` or `header` to Git-visible prompt | `owners[0]` / `true` | empty (prod) or `Warning:` (test file) | `0` |
| Unowned file (with or without prose/name advisory note) | `null` / `true` | empty | `0` |
| Missing prompt, malformed/`>64 KiB` bindings, or unreadable unbound head | `owners[0] ?? null` / `false` | empty | `0` |
| Queried `is_test_prompt_path` or file owned by `is_test_prompt_path` | per `resolveOwners` | `Error: misplaced test prompt: ...` | `1` |
| Missing `PATH`, outside Git, or escaping/non-canonical `PATH` | *(not run)* | finite stderr diagnostic | `2` |

- **Output formatting:**
  - `--json`: single-line JSON `pdd.owner.v1` + `\n` on stdout.
  - Human text: `<path>: <owners> (<source>[, not certain: treat as owned])` or `<path>: no owner[ (not certain: treat as owned)]`, followed by indented `  <note>` when non-empty and any stale/legacy hash lines. Handle `EPIPE` cleanly with exit `0`.

## Public contract

- `resolveOwners({ paths, allPaths, bindings, heads, prompts }) -> { schema_version: "pdd.owner.v1", files: OwnerEntry[] }`
  - `OwnerEntry`: `{ path: string, owner: string | null, owners: string[], source: "binding" | "header" | null, certain: boolean, note: string, headers: { prompt: string, sha256: string | null, expected: string | null, state: string, legacy: boolean }[] }`.
- `runOwner({ cwd, paths, json }) -> { exit_code: 0 | 1 | 2, stdout: string, stderr: string }`:
  - Uses injected read ports `git.files({ root }) -> { value: string[] | null }` (returns `null` when `root` is outside Git) and `fs.readHead({ path }) -> { value: string | null }`.

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`, `resolve_user_path`, `is_test_owned_path`, `is_test_prompt_path`.

## Moving-target parity notes

- When parsing `pdd-bindings.json` (`schema_version: "pdd.bindings.v1"` with array `modules`), entries lacking a string `module` field are skipped cleanly rather than invalidating the entire table, matching living `pdd`.
- `prompt_header_hash` preserves a leading UTF-8 BOM byte-for-byte (matching JS `TextDecoder(utf-8, { ignoreBOM: true })`).
- `prompt_claims` extracts opening-sentence file mentions containing either `/` or `.` (such as root `Cargo.toml`), stripping trailing sentence dots, and advisory name/path hints report `matched by path to ...` vs `matched by file name to ...`.
- Absent (`ENOENT`) queried files have no unreadable-head uncertainty (`certain: true`, empty `note`), whereas symlink, non-regular, permission, or binary files set `certain: false`.
