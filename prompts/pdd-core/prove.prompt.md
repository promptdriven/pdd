# Deterministic offline proof engine (`pdd-core prove`)

Own `crates/pdd-core/src/core/prove/mod.rs`. Provide the single stateless, repository-agnostic and language-agnostic offline proof runner (`runProve`) implementing **Mode A (Feature Map verification)** and **Mode B (Bug-contrast isolated git worktrees)** with zero AI calls and zero network calls.

## Domain decisions

- **Four distinct exit codes & strict upfront validation:**
  - Validate arguments BEFORE invoking Git or running any command:
    - `timeoutMinutes`: default `10`; must be integer in `1..=120`, else exit `2` with stderr diagnostic and zero `cmd.exec` calls.
    - Mode B activates when either `test` or `expect` is provided: BOTH `test` and `expect` MUST be non-blank strings (passing only one, or blank string, exits `2`). Each `--overlay GLOB` must pass `matches_glob` validation (`<= 256` chars, `<= 12` wildcards), and `--setup` if present must be non-blank (else exit `2`).
    - Outside a Git repository: stderr `"pdd prove works inside a Git repository.\n"`, exit `2`.

| Outcome | Exit code | Mode A (`verify`) triggers | Mode B (`bug-contrast`: `--test` + `--expect`) triggers |
| --- | --- | --- | --- |
| `Proved` | `0` | Offline lint clean, diff clean, repo test passes, all matching base-trusted `verify.paths` recipes pass, zero unmapped production surfaces, code-bound formal checks pass (or `not-applicable`/`missing` advisory), zero tamper/integrity regressions | Literal `CMD` fails non-setup on `base` with output containing `TEXT` AND exits `0` on `head` |
| `Failed` | `1` | Invalid base `verify` schema, hard lint errors, hard diff errors (`diff-focus-only`, `diff-conflict-marker`, `diff-shadow-bin`), failing repo test / verify recipe / formal test | `head-fails` (head exit != 0) or `base-passes` (base exit == 0) |
| *(usage)* | `2` | Invalid `--timeout` (outside `1..=120`) or outside Git | Blank/missing `--test` or `--expect`, invalid `--timeout`, invalid `--overlay` glob, or outside Git |
| `Not proved` | `3` | Unresolvable base ref, untrusted working-tree edits to `verify`/lint/referenced test scripts, `git status` failure, missing test runner, unmapped changed production surface, missing required capability (`needs`), multi-part integration gap, `proved_spec_model` / missing formal runner, timeout, or test-integrity regression (`newSkips`, `assertionDrops`, `removedTests`, `tableDrops`, `diff-mock-only-boundary`) | `base-unavailable`, `setup-error` (setup failure, import/syntax/compile/ENOENT/exit `126`/`127`, signals / exit `129..=192`, unsafe overlay), `wrong-reason` (base fails without `TEXT`), `base-timeout`, `head-timeout` |

- **Mode A (Feature Map verification — `pdd-core prove [--base REF] [--timeout MIN] [--json]`):**
  - Resolve `baseSha = merge-base(REF ?? defaultBaseRef ?? "HEAD~1", HEAD)` offline via `git.mergeBase`; if unresolvable, return `Not proved` (`exitCode: 3`).
  - **Base-trusted config authority:** load `pdd.json` strictly from `git show <baseSha>:pdd.json` via [Verify config](verify-config.prompt.md) so a candidate branch can NEVER weaken its own verification recipes. Compare working-tree `verify` config and referenced test scripts (`package.json` test scripts, repo-relative scripts in `verify.paths[].run`) against `baseSha`; if tampered or if shadow binaries exist (`node_modules/.bin/`, `.venv/bin/`, `venv/bin/`), refuse to run commands and return `Not proved` (`exitCode: 3`).
  - Record `dirty`, `dirtyFiles` (up to 12), and `proofScope` (`"commit" | "working-tree" | "unknown"`) from `git status --porcelain` BEFORE executing commands (failing closed as `Not proved` if `git status` fails).
  - Run offline lint ([Lint](lint.prompt.md)) with merge-base trust and diff spotlight.
  - Match `touchedFiles` against base-trusted `verify.paths` via `match_verify_paths`:
    - Any unmapped changed production surface (`unmapped_surfaces.len() > 0`) records a clear `notProvedReasons` item and yields `Not proved` (`exitCode: 3`).
    - Check every matched recipe's `needs` via `host.capabilities` and `match_capabilities`; any missing capability records a `notProvedReasons` item and yields `Not proved` (`exitCode: 3`).
  - Execute repo test command (`baseVerify.test ?? detect_repo_test_command`), every matching base-trusted `verify.paths[].run` recipe, and code-bound formal verification ([Formal verify](formal-verify.prompt.md)) via `cmd.exec` with `scrub_child_env` (stripping `VIRTUAL_ENV`, credentials, session vars) and `--timeout`. If neither `baseVerify.test` nor an auto-detected standard test runner exists, record `"No verify.test command configured in merge-base pdd.json and no standard test runner detected."` in `notProvedReasons` and return `Not proved` (`exitCode: 3`) — never fail open as `Proved`.
  - When `product/plan.md` defines `>= 2` parts, verify a cross-part integration recipe exists in base-trusted `verify.paths` and ran green when production surfaces changed (`[multi-part-integration-missing]` / `[multi-part-integration-not-executed]` -> `Not proved`).
- **Mode B (Bug-contrast isolated worktrees — `pdd-core prove --base REF --test CMD --expect TEXT [--overlay GLOB] [--setup CMD] [--timeout MIN] [--json]`):**
  - Resolve `baseSha` and `headSha` strictly offline via local `git merge-base`.
  - Create disposable detached temporary worktrees (`git worktree add --detach`) for `base` and `head` inside a unique temporary directory, with an unconditional cleanup guard (`Drop` / `finally` + signal handler) removing BOTH worktrees (`git worktree remove --force`) and the temp directory on exit, failure, timeout, or signal.
  - Overlay onto `base` worktree: union of changed test files (committed + uncommitted working-tree test files matching `is_test_owned_path` / colocated test files) and `--overlay GLOB` matches (mirroring deletions, preserving `+x` mode bits, rejecting symlinks and escaping paths). Mirror all uncommitted working-tree changes onto `head` worktree.
  - Scrub child env via `scrub_child_env` (explicitly stripping `VIRTUAL_ENV` leakage and credentials) before running optional `--setup CMD` and exact literal `--test CMD` on both worktrees under `--timeout MIN` (with 2-second process-group kill grace and 1 MiB output cap per phase).
  - Classify `base` output (`stderr` before `stdout`, normalizing leading `# ` / `E ` once):
    - Setup/import/syntax/compile/signal failures (`ERR_MODULE_NOT_FOUND`, `Cannot find module`, `ModuleNotFoundError`, `ImportError`, `SyntaxError`, `FileNotFoundError`, `ENOENT`, `ERROR collecting`, `command not found`, `error[E`, `[build failed]`, exit `126`/`127`, child signals, exit `129..=192`) -> `Not proved` (`reason: "setup-error"`, `exitCode: 3`) **even when output contains `TEXT`**. Clear `SyntaxError`/`ImportError`/`FileNotFoundError` ONLY when no hard setup failure occurred AND `--expect` names that error class with specific detail matching the normalized diagnostic error line itself.
    - Base exit `0` -> `Failed` (`reason: "base-passes"`, `exitCode: 1`).
    - Base non-setup failure missing literal `TEXT` -> `Not proved` (`reason: "wrong-reason"`, `exitCode: 3`).
    - Head exit `!= 0` -> `Failed` (`reason: "head-fails"`, `exitCode: 1`).
    - Base non-setup failure containing `TEXT` AND head exit `0` -> `Proved` (`reason: "proved"`, `exitCode: 0`).
- **Output & EPIPE:** `--json` writes `"pdd.prove.v1"` receipt to stdout; human mode prints concise verdict (`Proved` / `Failed` / `Not proved`), phase exits, formal status, and `notProvedReasons`. Handle `EPIPE` cleanly.

## Public contract

- `runProve({ cwd, base?, test?, expect?, overlay?, setup?, timeoutMinutes?, json }) -> { exitCode: 0 | 1 | 2 | 3, outcome: "Proved" | "Failed" | "Not proved" | "Usage", receipt: ProveReceipt | null, stdout: string, stderr: string }`:
  - `ProveReceipt`: `{ schema_version: "pdd.prove.v1", mode: "verify" | "bug-contrast", outcome: string, exit_code: integer, reason?: string, baseRef: string | null, baseSha: string | null, headSha: string | null, notProvedReasons: string[] }` (exact camelCase `notProvedReasons` matching living `pdd`; Mode A adds `dirty`, `proofScope`, optional `dirtyFiles` only when non-empty, `configSource`, `touchedFiles`, `changedSurfaces`, `completedPhases`, optional `abortedPhase`, `lint`, `diff`, `test`, `formal` with full binding/proof/tier/mutationControl fields, `paths` with full `id`/`name`/`status`/`exitCode`/`durationMs`/`matchedFiles`/`needs`/`run`/`stuck`/`summary`/`tier`/`timedOut`, and `proofTiers`; Mode B adds `overlayPaths`, `test`, `expect`, `base`, `head` with `ok`/`exitCode`/`durationMs`/`timedOut`/`stuck`/`summary`).
  - Uses injected ports `git.mergeBase({ root: cwd })`, `verify.loadConfig({ root: cwd })` (merge-base trusted Feature Map config), `cmd.exec({ key })` (`key` is `"<cwd>:<command>"` in Mode A — including `"<cwd>:git status --porcelain"`, `"<cwd>:<verify.test>"`, and `"<cwd>:<verify.paths[].run>"` — and `"<cwd>:base:<command>"` / `"<cwd>:head:<command>"` in Mode B), and `host.capabilities({ name })`.

## Dependencies

- [Paths and globs](paths-and-globs.prompt.md): `canonical_repo_path`, `is_test_owned_path`, `matches_glob`, `scrub_child_env`, `resolve_default_base_ref`.
- [Verify config](verify-config.prompt.md): `parse_verify_config`, `match_verify_paths`, `match_capabilities`, `detect_repo_test_command`.
- [File owner lookup](owner.prompt.md): `resolveOwners`.
- [Offline lint](lint.prompt.md): `runLocalLint`.
- [Formal verification](formal-verify.prompt.md): `inspectFormalFileBinding`.
