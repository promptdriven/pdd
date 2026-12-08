# Project setup and per-repo initialization

Own `crates/pdd-setup/src/project.rs`. This module plans and applies repository instructions for explicit `pdd init` and the separately confirmed repository step in [CLI setup](pdd-cli.prompt.md#setup-init-status-and-update).

## Domain decisions

- **Canonical four-line block (`PDD_BLOCK`):**
  - Line 1 is `<!-- pdd:start -->`.
  - Line 2 applies in ordinary coding-agent chats. For new features and behavior changes, start in Prompt Space by authoring or updating the owning English `.prompt.md` and Story cases. Run `pdd lint` and the applicable prompt checks or preview, then show the results and wait for the user's approval before writing implementation code. If the checks fail or are unavailable, stop and report what is blocked unless the user explicitly opts out.
  - Line 3 moves approved work into Code Space and requires verifying the implementation against the same Story cases and repository checks. It points to the installed `pdd` skill as the canonical workflow, naming `$pdd` in Codex and `/pdd` in Claude Code, Gemini, and Antigravity.
  - Line 4 is `<!-- pdd:end -->`.
- **Repository root and files:** Resolve the Git worktree root, including when invoked from a subdirectory. Explicit `pdd init` falls back to the invocation directory outside Git. Plan `AGENTS.md` on every invocation and `CLAUDE.md` when it already exists or Claude Code is detected. Detect Claude Code from its executable on PATH, its user configuration JSON, settings, or plugins, honoring a nonempty `CLAUDE_CONFIG_DIR`. A skills folder alone does not count.
- **Validation before writes:** Inspect entries without following symlinks initially. An instruction symlink must resolve to a regular file inside the project root. Preserve the symlink and update the resolved file. Deduplicate physical targets by canonical path. A broken or out-of-root symlink, non-regular or unreadable target, or malformed marker block prevents all instruction writes. Name the offending file and include the invariant, fix, and `pdd init` rerun command for unsafe targets and malformed markers.
- **Preserve user content:** Append the managed block with a blank line of separation when there are no markers. Replace the managed span in place when there is exactly one start line followed by exactly one end line. Preserve bytes outside that span and use CRLF for the block when the file contains CRLF, LF otherwise. A byte-for-byte match yields no write. Write changed files atomically through sibling temporary files, preserving existing permissions and using mode `0644` for new files.
- **Read-only preview:** Plan the same edits as init before making any writes. Expose only files with byte changes, in target order, with each target marked Create or Update. Show the actual file when a symlink resolves to a different in-repo path. Revalidate the plan after consent and refuse to write if the previewed inputs or targets have changed.
- **Scope:** Init writes only the planned instruction files. It detects language and test command but does not create `pdd.json`, edit root `.gitignore`, install skills, or configure MCP.

## Public contract

- `PDD_BLOCK: &str` contains the four marked lines without a trailing newline.
- `detect_project_stack(root: &Path) -> ProjectStack` returns optional string fields `language` and `test_command`. Inspect Node, Python, Go, Rust, Ruby, Maven, and Gradle manifests in that order. For Node, check TypeScript configuration and select pnpm, Yarn, Bun, or npm from the lockfiles. Omit the test command when the test script is blank or contains the npm placeholder.
- `setup_project_with_env(cwd: &Path, env: &BTreeMap<String, String>) -> Result<SetupProjectOutcome, String>` applies the instruction plan at `cwd`. The outcome contains `file: PathBuf` (the first target), `files: Vec<PathBuf>` (all targets), `updated_files: Vec<PathBuf>` (written targets), and `changed: bool` (whether any target was written).
- `init_project_with_env(cwd: &Path, env: &BTreeMap<String, String>) -> Result<InitProjectOutcome, String>` adds `root: PathBuf`, `in_git: bool`, and the optional stack fields to the same result fields. `setup_project(cwd)` and `init_project(cwd)` supply the current process environment to their respective operations.

## Dependencies

- Read the full [Prompting guide](../../skills/pdd/references/prompting.md) before changing this prompt.
- Follow the [public boundary](public-boundary.prompt.md).
- Use `pdd_infra::git::git_root` for worktree discovery, `pdd_infra::fs_safe` for JSON and file-mode handling, and [skills installation](skills-install.prompt.md) for executable detection.
