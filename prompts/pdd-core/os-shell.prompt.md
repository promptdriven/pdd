---
kind: native-only
reason: Executes real Git subprocesses, OS symlink-safe file descriptors, child test runners with process-group timeouts, disposable git worktrees, and stdout EPIPE handling that bound pure ports cannot fake.
---

# Native Rust OS, Git, filesystem, and process shell (`pdd-core`)

Own `crates/pdd-core/src/main.rs`, `crates/pdd-core/src/lib.rs`, `crates/pdd-core/src/native/mod.rs`, `crates/pdd-core/src/native/git.rs`, `crates/pdd-core/src/native/fs.rs`, and `crates/pdd-core/src/native/process.rs` (built via root `Cargo.toml` producing binary `target/release/pdd-core`). Wire every pure core module to live OS, Git, filesystem, and subprocess primitives while guaranteeing 100% native Rust execution (zero `node`, `npm`, `.mjs`, external `pdd`, network, or AI calls).

## Boundary and runtime contract

- **Crate & build contract (`Cargo.toml`):**
  - Single binary crate `pdd-core` version `"0.1.56"` producing `target/release/pdd-core` via `cargo build --release` and passing `cargo test` with exit code `0`.
  - Allowed runtime crates: strictly offline deterministic Rust crates (`serde`, `serde_json`, `sha2`, `roxmltree`, `regex`, and optionally `tempfile` or std-only). **Zero** HTTP/network crates, **zero** AI SDKs, **zero** calls to `node`, `npm`, `.mjs`, or external `pdd`.
  - Every owned `.rs` source file carries its top-of-file `// Prompt: prompts/...` header inside the first 4 KiB followed by a blank line (100% Truth).
- **Stdout `EPIPE` / `SIGPIPE` safety (`crates/pdd-core/src/main.rs`):**
  - Catch `io::ErrorKind::BrokenPipe` on every stdout write (and avoid panicking on `println!`, using explicit `writeln!` on locked stdout) so piping `pdd-core status | head -1` or `pdd-core files | head -1` exits `0` cleanly with empty stderr and zero panic backtrace.
- **Concrete port bindings matching linked checkable prompts:**

| Port operation | Native Rust implementation | Bounded / safety invariant |
| --- | --- | --- |
| `repo.resolveRoot` | `git rev-parse --show-toplevel` + canonicalize `cwd` and root (`LC_ALL=C`, `LANG=C`) | Returns `None` outside Git; never follows symlink outside canonical root |
| `git.files` | `git -c core.quotepath=false ls-files -z --cached --others --exclude-standard` | NUL-delimited parsing; sorted unique canonical repo-relative paths |
| `git.changedFiles` | Union of `git status --porcelain -z --untracked-files=all` (skipping `R`/`C` second NUL token), `git diff --name-only -z HEAD` (skipped cleanly when `HEAD` is unborn), and branch-diff widening `git diff --name-only -z <mergeBase>...HEAD` | Strictly offline local refs via `resolve_default_base_ref`; handles unborn `HEAD` gracefully |
| `git.entries`, `git.diff` | `git --literal-pathspecs -c core.quotepath=false diff --name-status -z -M` / `git diff --no-ext-diff` | Validates range syntax before invoking Git; handles unborn `HEAD` and untracked files |
| `git.diffSpotlight` | `BASE..WORKTREE` tracked diff + untracked non-ignored files + gitignore-aware shadow-binary detection (tracked venv binaries via `git ls-files`, tracked diff binaries via `git diff`, non-ignored untracked binaries via `git ls-files --others --exclude-standard` across nested `**/node_modules/.bin/**`, `**/.venv/bin/**`, `**/venv/bin/**`, plus on-disk check ONLY for core runtime shadow binaries `node`, `npm`, `python`, `python3`, `pytest`, `go`, `cargo`, `sh`, `bash` inside `node_modules/.bin/`) | Tracks old paths on renames/deletions; strips deleted paths from live lookup; never false-positives on gitignored third-party dev tools |
| `git.mergeBase` | `git merge-base <baseRef> HEAD` + `git rev-parse HEAD` + `git show <baseSha>:pdd.json` + disposable `git worktree add --detach` | RAII `Drop` guard + Ctrl-C/SIGTERM cleanup ALWAYS runs `git worktree remove --force` and removes temp dir |
| `fs.readHead`, `fs.readInstruction`, `fs.readFile` | Per-ancestor `symlink_metadata` check + `O_NOFOLLOW` open (Unix) + canonical containment check against canonical Git root; `fs.readHead` distinguishes absent (`ENOENT`) from unreadable (symlink, non-regular, permission, binary) and text reads decode non-UTF-8 bytes lossily (matching Node `utf8`) | Hard byte caps: `4,096` head (`4,097` probe to detect cut line), `65,537` for `pdd-bindings.json`, `262,144` for `CLAUDE.md`/`AGENTS.md` (allowing in-repo regular symlink targets), `2 MiB` lint files, `10 MiB` update files, `8,192`-byte NUL binary probe |
| `preflight.findTests`, `preflight.readPrompt`, `preflight.promptMarkdownTargets`, `preflight.promptRefusal`, `preflight.promptSchemaRefusals`, `preflight.preflight` | In-process calls to `crates/pdd-core/src/core/discovery.rs` and `crates/pdd-core/src/core/scenario_preflight.rs` over `git.files` + `fs.readFile` | Zero external `runtime-seam` or JS process calls; isolates per-file errors without leaking source text |
| `verify.loadConfig`, `owner.findOwners` | In-process calls to `crates/pdd-core/src/core/prove/verify_config.rs` and `crates/pdd-core/src/core/owner.rs` over safe `fs.readFile` (`noFollow`) | `pdd.json` symlinks refused fail-closed |
| `cmd.exec` | Isolated child process spawning (`sh -c <literal>` on Unix for user-supplied `--test`/`--setup` and base-trusted `verify.paths[].run` / `verify.test`) with `scrub_child_env` (stripping `VIRTUAL_ENV`, `PYTHONHOME`, `NODE_OPTIONS`, `NODE_TEST_CONTEXT`, credentials) | Separate process group (`setpgid(0, 0)`), hard wall-clock `--timeout` (`1..=120` min, default 10 min), `SIGTERM` to `-pgid` then 2s grace then `SIGKILL`, bounded output capture (`1 MiB` for prove phases, `16 MiB` for formal runners) |
| `host.capabilities` | Probes `PDD_CAPABILITIES` env, `is_terminal()` for `tty`, `docker`/`browser`/`ios-simulator` PATH/tool availability without network calls | Deterministic boolean map |

## Error mapping and failure behavior

| Native OS / Git / Process failure | Fail-closed mapping |
| --- | --- |
| `BrokenPipe` (`EPIPE`) on `stdout` | Flush nothing further, empty `stderr`, exit `0` |
| Outside Git repo (`git rev-parse` non-zero) | Command-specific stderr (`"pdd <cmd> works inside a Git repository.\n"` / `"pdd files works in a Git repository.\n"`), exit `2` |
| Path escapes repo, symlink traversal, `pdd.json` / `pdd-bindings.json` symlink | Refuse path with exit `2` (or `certain: false` for unreadable/oversized bindings in `owner`) |
| Unreadable individual prompt/test in `files` | Per-file `refusals[]` entry (`source-unreadable`), continue other files, exit `0` |
| Child command timeout in `prove` | Kill process group (`-pgid`), remove worktrees, return `Not proved` (`base-timeout` / `head-timeout`), exit `3` |
| Missing command binary (`ENOENT`, exit `126`/`127`) or child signal (`129..=192`) in `prove` Mode B | Classify `setup-error` -> `Not proved`, exit `3` (even if stderr/stdout contains `--expect` text) |
| Invalid CLI args, unknown flags, missing operands | Print clear diagnostic to `stderr` before any Git/FS call, exit `2` |

## Real-host verification cases

Exercise the real compiled `target/release/pdd-core` binary (plus Rust library modules) via `cargo test` with zero mocked-only substitutes, matching the 5 `verify.paths` recipes in `pdd.json`:

1. `tests/cli_surface.rs` (`cli-and-build`): spawn `pdd-core --help`, `pdd-core <subcmd> --help`, `pdd-core --version` (`0.1.56`), unknown flags/commands (exit `2`), outside-Git invocation (exit `2`), and real pipe truncation (`pdd-core files | head -c 10` verifying exit `0` with no Rust panic on `EPIPE`).
2. `tests/core_discovery_formal.rs` (`shared-and-discovery`): seeded PRNG / finite exhaustive formal property tests directly against `crates/pdd-core/src/core/paths.rs`, `crates/pdd-core/src/core/glob.rs`, `crates/pdd-core/src/core/discovery.rs`, `crates/pdd-core/src/core/scenario_preflight.rs`, and `crates/pdd-core/src/core/prove/verify_config.rs` (canonical path invariants, `.GIT` casing, linear glob DP non-backtracking bounds, Story/test pairing conflicts, Feature Map `run` omission).
3. `tests/core_commands.rs` (`status-owner-files-update`): real temporary Git repositories exercising `pdd-core status` (including `CLAUDE.md -> AGENTS.md` in-repo symlink vs escaping symlink, `--changed` branch-diff widening, `pdd.status.v1`), `pdd-core owner` (binding > header precedence, nested fenced code blocks, payloads `> 4,096` bytes with cut final line, `> 64 KiB` bindings fail-closed, misplaced test prompt exit `1`), `pdd-core files` (unreadable prompt isolation, transitive closure, `pdd.files.v1`), and `pdd-core update` (diff symbols across JS/Python/Go/Rust, hashless `changed` reminder vs stale legacy sha256 `drifted`, `--write` refusal exit `2`).
4. `tests/core_lint.rs` (`lint-and-svg`): real temporary Git repos exercising `pdd-core lint` (`--local`, `--diff`, `--json`), invalid YAML frontmatter, `inverted-native-only-dependency`, broken headers/links, dependency cycles, oversized prompts, Story errors + broken prompt refs, compact Short JSON / app-map preflight, and real `roxmltree` SVG wireframe tests (malformed XML, missing/invalid `viewBox`, out-of-bounds rect, overlapping sibling regions, control IDs vs non-control attrs & negated prose).
5. `tests/core_prove.rs` (`prove-and-formal`): real temporary Git repos with commits & branches exercising `pdd-core prove` Mode A (merge-base trusted `pdd.json` ignoring tampered working-tree `verify.paths`, `Proved` exit `0`, unmapped surface / missing capability `Not proved` exit `3`, failing test `Failed` exit `1`) and Mode B (isolated worktrees, working-tree test overlay + `--overlay GLOB`, `--setup`, inherited `VIRTUAL_ENV` stripped, `setup-error` exit `3` even when `--expect` text appears, timeout cleanup, and verifying zero leftover temp worktrees in `git worktree list`).

## Dependencies

- [CLI parser and router](./cli.prompt.md)
- [Paths and globs](./paths-and-globs.prompt.md)
- [Verify config](./verify-config.prompt.md)
- [Discovery and scenario preflight](./discovery.prompt.md)
- [File owner lookup](./owner.prompt.md)
- [Authored files inventory](./files.prompt.md)
- [Offline repository status](./status.prompt.md)
- [Read-only prompt drift update](./update.prompt.md)
- [Story lint](./story-lint.prompt.md)
- [SVG wireframe lint](./svg-lint.prompt.md)
- [Offline structural lint](./lint.prompt.md)
- [Formal verification](./formal-verify.prompt.md)
- [Deterministic offline proof engine](./prove.prompt.md)
