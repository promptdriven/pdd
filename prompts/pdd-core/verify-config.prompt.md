# Feature Map verify config, capabilities, and repo test detection

Own `crates/pdd-core/src/core/prove/verify_config.rs`. Provide the single shared parser, glob matcher, status projection, host capability evaluator, and auto-detected test-command selector for the `pdd.json` `"verify"` Feature Map consumed by both `status` and `prove`. Pure module: zero filesystem I/O, zero subprocesses, zero network or AI calls.

## Domain decisions

- **Schema & bounds (`parse_verify_config`):**
  - When `raw_json` is `null` (file absent), return `{ configured: false, load_status: "absent", source: null, test: null, report: null, formal_command: null, mutation_command: null, paths: [], errors: [] }`.
  - Parse `raw_json` as JSON object; invalid JSON or non-object root returns `load_status: "invalid"` with a descriptive entry in `errors[]`.
  - When top-level `"verify"` is absent or `null`, return `configured: false, load_status: "ok"` with empty `paths`.
  - Under `"verify"` (must be a JSON object):
    - `test`, `formal_command`, `mutation_command`: optional non-blank strings.
    - `report`: optional canonical repo-relative path (`canonical_repo_path`).
    - `paths`: optional array of at most `100` entries. Each entry must be an object with:
      - `id`: required unique non-blank identifier of 1 to 64 ASCII characters starting with an ASCII letter or digit and continuing with ASCII letters, digits, `.`, `_`, or `-`.
      - `name`: optional string (defaults to `id` when omitted or blank).
      - `scope`: optional string (`integration`, `cross-part`, `journey`, `e2e`, or omitted).
      - `when`: required non-empty array of valid glob strings validated by `matches_glob` / `compile_glob_matcher` (`<= 256` chars, `<= 12` wildcards).
      - `run`: required non-blank string command.
      - `needs`: optional array of non-blank capability strings (default `[]`).
  - Collect all schema errors without panicking; set `load_status: "invalid"` whenever `errors` is non-empty.
- **Glob matching & surface coverage (`match_verify_paths`):**
  - Filter `touched_files` through `is_production_surface_file` into sorted deduplicated `changed_surfaces`.
  - A `verify.paths` entry matches when any `when` glob matches any path in `touched_files` (using linear-time `matches_glob`). Preserve `verify.paths` declaration order in `matched[]`, each carrying `{ id, name, scope, run, needs, matched_files }`.
  - `unmapped_surfaces` contains every path in `changed_surfaces` matched by zero `verify.paths[].when` globs, sorted ascending.
- **Status view projection (`project_status_verify`):**
  - Project `VerifyConfig` for `pdd.status.v1`: `{ test, paths: [{ id, name, when, needs }], matched: matched_ids, errors? }`.
  - **Hard rule:** NEVER include `run` inside `pdd.status.v1` `verify.paths[]` entries, and include `errors` only when non-empty.
- **Host capability evaluation (`match_capabilities`):**
  - Start from probed host capabilities map (`tty`, `docker`, `browser`, `ios-simulator`, `account:<name>`, custom strings).
  - Apply optional `PDD_CAPABILITIES` comma-separated tokens: `cap` sets `true`; `!cap` sets `false`.
  - Apply explicit caller overrides (`overrides` map), where explicit `false` overrides env.
  - Return `{ satisfied: missing.length == 0, missing: sorted_missing_needs }`.
- **Auto-detected repo test command (`detect_repo_test_command`):**

| Priority | Repo root indicator | Detected command |
| --- | --- | --- |
| 1 | `package.json` with non-blank `scripts.test` not matching `/no test specified/i` | `pnpm test` (if `pnpm-lock.yaml`), `yarn test` (if `yarn.lock`), else `npm test` |
| 2 | `package.json` listing `vitest` in `dependencies` or `devDependencies` | `npx vitest run` |
| 3 | `go.mod` | `go test ./...` |
| 4 | `Cargo.toml` | `cargo test` |
| 5 | `pyproject.toml`, `pytest.ini`, or `setup.cfg` | `PYTHONPATH=src pytest` if `src/` exists, else `pytest` |
| 6 | None of the above | `null` |

## Public contract

- `parse_verify_config({ raw_json, source_path }) -> VerifyConfig`
- `match_verify_paths({ config, touched_files }) -> { matched: MatchedPath[], changed_surfaces: string[], unmapped_surfaces: string[] }`
- `project_status_verify({ config, matched_ids }) -> StatusVerifyView`
- `match_capabilities({ needs, probed, env_capabilities, overrides }) -> { satisfied: boolean, missing: string[] }`
- `detect_repo_test_command({ root_entries, has_src_dir, package_json }) -> { command: string | null }`

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`, `is_production_surface_file`, `matches_glob`.
