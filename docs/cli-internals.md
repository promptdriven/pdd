# CLI details

This public advanced reference covers PDD's workspace crates, runtime delegation, limits, file formats, caches, waits, and recovery steps. For setup and everyday commands, see the [Usage guide](USAGE.md) and the [CLI reference](cli.md).

| Area | Sections |
|---|---|
| Architecture | [Rust workspace and runtime architecture](#rust-workspace-and-runtime-architecture) |
| Setup | [Setup, skills and health checks](#setup-skills-and-health-checks) · [Where the skill goes](#where-the-skill-goes) · [Uninstall](#uninstall) |
| Inspect a repository | [Inspect authored files](#inspect-authored-files) · [Find the prompt that owns a file](#find-the-prompt-that-owns-a-file) · [Inspect changed code files against owning prompts](#inspect-changed-code-files-against-owning-prompts) · [Project lint and verification rules](#project-lint-and-verification-rules) |
| Autopilot | [Workflow configuration and playbooks](#workflow-configuration-workflowmd-and-playbooks) · [Execution pipeline and trust boundaries](#tick-pipeline-worktrees-and-trust-boundaries) · [Local state and personal profile](#post-merge-circuit-breaker-and-local-state) · [GitHub API budget](#github-api-budget) |
| Accounts | [Machine and account health](#machine-and-account-health) · [Cloud accounts](#cloud-accounts) |
| Tests, cards and lint | [What a check sends](#what-a-check-sends) · [Tests on the Prompt Interpreter](#tests-on-the-pdd-interpreter) · [Code targets](#code-targets) · [Cache and reuse](#cache-and-reuse) · [Waits, limits and results](#waits-limits-and-results) · [Lint rules and screen checks](#lint-rules-and-screen-checks) · [Prompt SVG cards](#prompt-svg-cards) · [Prompt coverage](#prompt-coverage-and-native-only-declarations) · [Explain resource bindings](#explain-resource-bindings) · [Inspect a call cap](#inspect-a-call-cap-before-paid-work) |
| Prompt Interpreter | [Run a prompt or Story interactively](#run-a-prompt-or-story-interactively) · [Use your program for real](#use-your-program-for-real) · [Named agent launchers](#many-accounts) · [Sessions, serving and waiting](#sessions-serving-and-waiting) · [Whole-product journeys](#whole-product-prompt-interpreter) · [Prompt Interpreter MCP tools](#try-tools-for-your-agent) |
| Other | [Shared records](#shared-records) · [Prompt review and approvals](#prompt-review-and-approvals) · [Version details](#version-details) · [Formal-to-vector export](#formal-to-vector-export) |

## Rust workspace and runtime architecture

PDD is built as a 10-crate Rust workspace (`crates/pdd-*`) paired with a thin Node.js npm launcher (`bin/`), the Client JIT and runtime runner host (`runtime-jit/`), and the managed `@promptdriven/runtime-client` package:

| Component | Path | Responsibility |
|---|---|---|
| Shared infrastructure | `crates/pdd-infra` | Atomic private file I/O, subprocess runner, TOML/JSON parsing, path hygiene, CLI version pinning, Git/GitHub helpers, and secret redaction. |
| Core discovery & ownership | `crates/pdd-core` | Prompt/Story/test/contract discovery, GFM heading section slicing (`MarkdownSections`), 64 KiB contract-cap accounting, `<details>` table parsing, ownership (`pdd owner`, `pdd status --changed`), compact scenario compiler, `pdd.arch-graph.v1` graph, and `verify.checks` metadata. |
| Visual card renderer | `crates/pdd-draw` | Pure-Rust deterministic `<stem>.prompt.svg` card renderer (`pdd draw` and `pdd draw --check`, `--theme auto\|light\|dark`, `--out-dir`). Zero AI or network calls. Uses local Git for card migration. |
| Offline & AI lint | `crates/pdd-lint` | Offline structural, SVG safety/`viewBox`, scenario compile, and `--diff` lint engine (`pdd.local-lint.v1`); advisory read-only AI review (`pdd lint --ai`) with 6 compiled checklists; headless Chrome/Chromium screen-vs-drawing comparator (`pdd test --screen`); and `pdd vector export`. |
| Setup & host health | `crates/pdd-setup` | `pdd setup`, `pdd init`, `pdd doctor` (`pdd.doctor.v1`), `pdd request-access`, `pdd uninstall`, `pdd update`, `pdd install herdr`, bundled `/pdd` and `/autopilot` skills embedded via `include_str!`, and per-agent MCP registration. |
| Verification gate | `crates/pdd-prove` | `pdd prove` runs diff-scoped offline lint, diff hygiene, matched `verify.checks`, and repository tests. Verification trusts the merge base by default. `--trust-worktree` selects local config and `--isolated` uses a disposable Git worktree. `pdd prove contrast` runs base and head regressions in temporary Git worktrees. |
| Runtime delegation & local targets | `crates/pdd-runtime` | Thin bridge (`bridge.rs`) to `@promptdriven/runtime-client`, managed version resolver and atomic auto-updater (`manager.rs`, `~/.pdd/runtime-client/current`), `DEFAULT_RUNTIME_URL` (`crates/pdd-runtime/src/client/auth.rs`), local code-target runner (`--target code` / `--target both`), blind-build runner, and Client JIT launcher (`jit.rs`). |
| Cloud accounts & wrappers | `crates/pdd-accounts` | PDD Cloud account leasing, isolated homes, gateway-grant rotation, seat sharing, and wrapper binaries (`pdd-codex`, `pdd-claude`, `pdd-agy`). |
| Metrics | `crates/pdd-metrics` | Daily/weekly issue pool, PR throughput, merge conversion, in-review backlog, and regression reporting (`pdd metrics`). |
| Primary CLI | `crates/pdd-cli` | `pdd` binary entrypoint, command catalog (`routes.rs`, `help_data.rs`), parser, dispatcher (including the offline `pdd autopilot` guide and `pdd install herdr`), and `bash`/`zsh` shell completion generator. |
| npm launcher | `bin/` | Thin Node.js launcher (`launcher.mjs`, `pdd.mjs`, `pdd-codex.mjs`, `pdd-claude.mjs`, `pdd-agy.mjs`) that execs the prebuilt native Rust binary from `@promptdriven/pdd-<platform>`. |
| Client JIT & runtime runner host | `runtime-jit/` | Node.js (>= 22.16.0) host scripts: `runtime-runner.mjs` (delegates hosted `pdd test`, `pdd run`, `pdd mcp`, `pdd jobs`, and `pdd lint --remote` to managed `@promptdriven/runtime-client`) and `bridge.mjs` + `module-host.mjs` + `cache.mjs` + `operations.mjs` + `sim-ast-vm.py` (Client JIT local execution host). |

**Offline commands** (`pdd lint`, `pdd draw`, `pdd status`, `pdd owner`, `pdd init`, `pdd prove`, `pdd doctor`, `pdd autopilot`, `pdd help`, plus local `pdd uninstall`) run natively in the compiled Rust binary with zero network, zero AI, and zero Node calls. Native Rust **Cloud & network commands** (`pdd setup`, `pdd update`, `pdd request-access`, `pdd accounts`, `pdd codex`/`pdd claude`/`pdd agy`, `pdd install herdr`, `pdd metrics`) also run natively without Node. Hosted Prompt Interpreter commands (`pdd test`, `pdd run`, `pdd lint --remote`, `pdd mcp`), Client JIT (`pdd test --jit`, `pdd jit`), and the npm launcher require **Node.js >= 22.16.0**.

### Managed `@promptdriven/runtime-client` seam

`crates/pdd-runtime/src/manager.rs` resolves `@promptdriven/runtime-client` in priority order:

1. Explicit `PDD_RUNTIME_CLIENT_PATH` (must contain valid `package.json` and `src/index.mjs`).
2. Higher SemVer between `~/.pdd/runtime-client/current` (managed copy) and the copy bundled alongside `@promptdriven/pdd`.
3. First-run atomic install of `@promptdriven/runtime-client@>=2.2.0 <3.0.0` into `~/.pdd/runtime-client/` when neither managed nor bundled copy exists (also pre-staged during `pdd setup` and refreshed during `pdd update`).

Only `pdd test`, `pdd lint --remote`, `pdd run <PROMPT.md|STORY|.>` (and shorthand `pdd <PROMPT.md|STORY|.>`), and `pdd mcp` contact the Prompt Interpreter (`PDD_RUNTIME_URL`, defaulting to `DEFAULT_RUNTIME_URL` in `crates/pdd-runtime/src/client/auth.rs`) using the user's `gh` token.

## Setup, skills and health checks

`pdd setup [--yes] [--agent LIST] [--prompt-space] [--skills-dir PATH] [--skip-repo]` embeds `skills/pdd/` and `skills/autopilot/` directly into `crates/pdd-setup/src/skills/bundled.rs` via `include_str!` and copies them to user-global skill folders: `~/.agents/skills` (Codex and Gemini CLI), `~/.claude/skills` (or absolute `$CLAUDE_CONFIG_DIR/skills`, skipping duplicate copies when the Claude Code plugin is detected in `installed_plugins.json`), and `~/.gemini/skills` + `~/.gemini/config/skills` when Antigravity (`agy` on `PATH`, `~/.gemini/antigravity-cli`, `~/.gemini/config/mcp_config.json`, or existing PDD skills in either Antigravity skill folder) is detected. Pass `--skills-dir PATH` to target a custom skill folder. Setup also syncs existing PDD-managed folders in `~/.codex/skills` and `$CODEX_HOME/skills`.

The bundle includes the [ports and native code guide](../skills/pdd/references/ports-and-native.md) and the [Story harness guide](../skills/pdd/references/story-harnesses.md) under `pdd/references/`. CI caps `skills/pdd/SKILL.md` at 6,144 bytes, the prompting and Story guides at 8,192 bytes each, and other PDD references at 15,360 bytes each.

Normal setup applies the machine-wide Prompt Space block for detected agents with terminal confirmation or `--yes`, at any access status. For dotfile symlinks, setup preserves the link and updates the regular file it points to when you own that file. A failure reports the affected path and its fix while setup continues with the other agents. The access status check retries connection errors up to three attempts and leaves `pdd request-access --status` under Next if it still cannot connect.

`pdd setup`, `pdd update`, and the once-per-version automatic sync on normal CLI commands recognize real PDD-managed folders carrying `.pdd-skill.json` or `pdd-skills:` frontmatter, replacing older or same-version differing copies with a `.pdd-skill.json`-marked copy, adding missing bundled skills, removing PDD-managed retired split skills, and unlinking dangling retired symlinks or retired symlinks pointing into another user agent skill directory. Do not hand-edit PDD-managed folders; unrelated custom skills, unmarked folders without `pdd-skills:` frontmatter, and symlinks pointing into developer git checkouts are never touched.

Setup shows a per-agent summary of planned PDD MCP configuration changes for detected Codex, Claude Code, Gemini CLI, and Antigravity (`agy`) configs, then asks once (`[y/N/d]`, where `d` prints the raw TOML/JSON preview). `--yes` applies MCP registration without prompting, as it answers every machine setup question; internal `--update` refreshes only already-registered stale PDD entries silently and skips unregistered agents; non-interactive runs without `--yes` skip MCP writes safely. Empty JSON agent configs initialize cleanly as `{}` while preserving permissions. Registrations pin the running `pdd` binary path and update stale entries in place while preserving unrelated keys and formatting:

- **Codex:** `$CODEX_HOME/config.toml` (default `~/.codex/config.toml`), `mcp_servers.pdd` with `default_tools_approval_mode = "approve"`.
- **Claude Code:** `mcpServers.pdd` in its configuration.
- **Gemini CLI:** `mcpServers.pdd` in `~/.gemini/settings.json` with server trust.
- **Antigravity:** `mcpServers.pdd` in `~/.gemini/config/mcp_config.json`.

Symlinked agent configs are skipped with a warning and exit `0`, and a failure in one agent never blocks healthy agents. Setup also checks prerequisites (`git`, `Node >= 22.16.0`, `gh`), checks PDD Cloud access/waitlist, pre-stages `@promptdriven/runtime-client`, and reports `PATH` conflicts, competing installs across version managers (Volta, nvm, fnm, mise, asdf, pnpm, Homebrew, global npm, Python/conda/uv/pipx), and login-subshell (`zsh -lc` / `bash -lc`) `PATH` splits.

`pdd doctor [--json]` runs a read-only host health check without modifying any files:

1. **CLI & Node runtime:** running `pdd` version, install kind, binary path, repository `pdd.json` `cli_version` pin, managed `@promptdriven/runtime-client`, and Node.js (`>= 22.16.0`) on `PATH`.
2. **Installs & shell PATH:** all `pdd` executables across `PATH` and package/version managers plus login-subshell parity and legacy shell block detection (`# >>> pdd accounts auto >>>`).
3. **Agent skills:** inspects `~/.agents/skills`, `~/.claude/skills` (or `$CLAUDE_CONFIG_DIR/skills`), `~/.gemini/skills`, `~/.gemini/config/skills`, and `~/.codex/skills` (`$CODEX_HOME/skills`) for current, missing, stale, or retired PDD skills.
4. **Agent MCP configs:** inspects Codex, Claude Code, Gemini CLI, and Antigravity MCP config files for missing entries, stale paths, empty/malformed files, and symlinks.
5. **GitHub CLI (`gh`):** bounded read-only sign-in check (advisory so offline setups stay healthy).

`pdd doctor` exits `0` when required checks pass, `1` when actionable issues are found, and `2` on invalid arguments. `--json` emits `pdd.doctor.v1`.

`pdd init` initializes the current repository without touching user-global skills, MCP configs, or root `.gitignore` (code tests create a local-report ignore file under `.pdd/` when needed). It adds or refreshes the 4-line `<!-- pdd:start -->`...`<!-- pdd:end -->` block in `AGENTS.md` (and `CLAUDE.md` when Claude Code is detected or `CLAUDE.md` exists), marks `.pdd/cards/**` and `*.prompt.svg` as generated in `.gitattributes`, preserves LF/CRLF endings, follows in-repo symlinks while refusing out-of-repo symlinks, and reports detected language and test command.

### Where the skill goes

| You run | Codex & Gemini CLI | Claude Code | Antigravity |
|---|---|---|---|
| `npx skills add promptdriven/pdd` | `.agents/skills/` in your project | `.claude/skills/` in your project | — |
| `npx skills add promptdriven/pdd -g` | `~/.agents/skills/` | `~/.claude/skills/`, or `$CLAUDE_CONFIG_DIR/skills/` | — |
| `pdd setup` | `~/.agents/skills/` | `~/.claude/skills/`, or `$CLAUDE_CONFIG_DIR/skills/` (skips duplicating when Claude Code plugin is installed) | `~/.gemini/skills/` and `~/.gemini/config/skills/` |

`pdd` never copies skills into your repository. Each `SKILL.md` records `pdd-skills: VERSION` under `metadata:` in its frontmatter.

### Uninstall

Use the built-in uninstaller to preview and cleanly remove PDD skills, MCP registrations, managed `@promptdriven/runtime-client` cache, `~/.local/state/pdd`, and legacy shell auto-switch blocks without touching personal `~/.claude` or `~/.codex` data:

```sh
pdd uninstall --dry-run
pdd uninstall
```

Pass `--yes` to skip interactive confirmation or `--skills-dir PATH` to include a custom skill folder. Then uninstall the package itself:

```sh
npm uninstall -g @promptdriven/pdd   # or: uv tool uninstall pdd-cli
```

If skills were installed separately with `npx skills`, run `npx skills remove -g pdd` (omit `-g` for a project-local install).

## Inspect authored files

`pdd status --files [--all] [--json]` lists discovered prompts, Stories, tests, and orphans using local repository discovery only — with zero preflight, sign-in, interpreter, or file-write calls.

In text mode, sections with 20 or fewer items list every repository-relative path; larger sections group by folder with counts and suggest `--all` or `--json`. `--json` emits `schema_version: "pdd.status.v1"` with full sorted `prompts`, `stories`, `tests`, and `orphans` arrays plus counts and `verify` metadata.

## Find the prompt that owns a file

`pdd owner <file...> [--json]` shows which prompt owns each file using local working files only (zero sign-in, network, or file writes). `PATH` is relative to the current folder and must stay inside the repository.

A top-of-file `Prompt: PROMPT` comment assigns ownership. PDD checks the first 4 KiB and recognizes `Generated from PROMPT` comments in the same window. Use the syntax for the file’s format, such as `/* Prompt: ... */` in CSS or `# Prompt: ...` in TOML, systemd units, and Caddyfile. JSON, plain text, CSV, and binary files are unowned. See the [owner-line standard](../skills/pdd/references/prompting.md#2-100-truth-rule-top-of-file-headers-and-hybrid-brownfield-prs).

Prose and filename matches can produce an advisory note. An unowned file has `owner: null`, `owners: []`, and `source: null`. PDD reports `certain: false` if a header names a missing prompt or the file could not be read.

```text
crates/pdd-draw/src/lib.rs: prompts/cli/prompt-draw.prompt.md (header)
app/queue.ts: no owner
  hint: prompts/queue.prompt.md mentions this path; add `// Prompt: prompts/queue.prompt.md` to claim ownership
docs/guide.md: no owner
```

With `--json`, `pdd owner` prints `{"schema_version":"pdd.owner.v1","files":[...]}` where each row has `path`, `owner`, `owners`, `source` (`header` or `null`), `certain`, `note`, and `headers`. Each `headers` row reports `prompt`, `sha256`, `expected`, `state` (`current`, `stale`, `none`, or `unknown`), and `legacy`. Canonical path-only headers (`none`) add no extra warning line; stale or legacy hashes report the expected hash. If a prompt claims ownership of a test file (`test/**`, `tests/**`, `*.test.*`, `*_test.*`, or `test_*.*`), `pdd owner` writes a non-blocking warning to stderr and keeps exit `0`. Paths outside a Git repository exit `2`.

## Move owners into file comments

Run `pdd migrate` from anywhere in the checkout to move the owners in `pdd-bindings.json` into file comments. PDD preserves required preambles, prints each file it leaves unowned, and removes the list after saving the owner lines. If a path or owner conflicts, PDD keeps the list for a retry. A checkout without the list prints `No pdd-bindings.json found.` and exits `0`.

`pdd owner`, `pdd status`, and `pdd test` stop with exit `2` when the list is present and direct you to `pdd migrate`.

## Inspect changed code files against owning prompts

`pdd status --changed [PATH...] [--from RANGE] [--branch] [--all] [--check] [--json]` inspects changed code files against their owning `.prompt.md` contracts using local Git metadata and working-tree files only (read-only, zero AI calls, zero network calls). `--from`, `--branch`, or `--check` implies `--changed`.

Scope selection:

- Explicit `PATH...` scopes strictly to those repository-relative files.
- `--from RANGE` (`<base>..<head>` or `<base>`, meaning `<base>..HEAD`) scopes to files touched in that Git range.
- `--branch` diffs from `merge-base(defaultBranch, HEAD)` against the working tree.
- `--all` inspects all prompt-mapped files in the repository.
- Omitting scope flags inspects staged, unstaged, and untracked non-ignored changes (widening automatically to `--branch` on clean feature branches, or to `--all` during `--check` when no owned modules or prompts are in scope).

Default mode prints each affected prompt's status (`current`, `reconciled`, `changed`, `prompt-changed`, `prompt-missing`, `prompt-stale`, or `deleted`), diff stats, changed exported/top-level symbols, and advisory reminders, exiting `0`. `--check` exits `1` only on broken ownership links (`prompt-missing`, invalid prompt path, misplaced test prompt, an owned module deleted in the selected scope, or stale legacy hash). `--json` emits `pdd.status.v1` with `changed`, `changed_map`, and optional `check`. Path traversal (`..`), symlinks, secret-looking paths, and binary owned files exit `2`.

## Project lint and verification rules

Configure repository-specific lint rules, CLI version pin, code targets, and real-path verification recipes in root `pdd.json`:

- `"cli_version"`: optional minimum/pinned PDD CLI version checked by `pdd doctor` and `pdd prove`.
- `"lint"`: tune built-in structural rules (`"off" | "warn" | "error"`), ignore paths (`ignore_paths`), and allow cross-root non-dependency navigation links (`allowed_external_link_prefixes`). Offline lint validates `lint`, `verify`, and `runtime` settings.
  - For `kind: native-only` prompts, `native-only-stale-path` checks only explicit repository artifact declarations: frontmatter `owns:` entries (YAML list or single path, kept strict even for invalid paths), ``Own `path` `` lines, and relative Markdown links (`[label](path)`) to repository files (honoring exact letter case, workspace/lint exclusions, external/URL skips, and `lint.allowed_external_link_prefixes`). On `Own` prose lines, lint strips any `#fragment` suffix from each inline-code span (skipping `#fragment` spans whose prefix has neither `/` nor `.`, such as `Server#start()`), skips URI schemes (`https://...`, `file:/...`, `mailto:...`), absolute `/...` paths, escaping `../...` paths, and `..` traversals cancelling non-indexed punctuated segments (while preserving traversals through indexed directories such as `src/R&D/../Provider.py`), normalizes repository-relative paths, and checks any name matching a visible artifact regardless of case (including punctuated names such as `R&D.custom`, `./r&d.custom`, or `app/@modal/Page.tsx`), plus non-indexed spans whose segments avoid whitespace and ASCII shell/URL/glob punctuation except `-`, `.`, `_`, `/`, directory prefixes matching an existing indexed visible directory, or `+`/`@` beneath an existing indexed ancestor directory (so deleted files or removed subfolders like `app/@modal/page.tsx` when `app/@modal/other.tsx` remains, `src/routes/about/+page.svelte` when `src/routes/` exists, `assets/icons/logo@2x.png`, and `src/@types/global.d.ts` still warn while unindexed `@scope/provider`, `image/svg+xml`, or `!src/provider.py` stays skipped) that are repository-relative paths with `/` or bare root filenames (not starting with `.`) with a recognized lowercase file extension or root manifest prefix (`Dockerfile.`, `Caddyfile.`, `Containerfile.`, `Makefile.`); bare leading-dot extension literals (`.app`, `.prompt.md`, `.ui.svg`, `.d.ts`), version strings (`0.164.0`), uppercase/mixed-case dotted symbols (`pkg.AdapterRequest`, `threading.Lock`, `pkg.JSON`), and non-matching hostnames (`api.openai.com`) are skipped, while a bare name colliding with a lowercase extension (such as `docs.rs`) is checked as a filename unless written with a URL scheme (`https://docs.rs`), and missing root dotfiles or files with uncommon extensions can use `./` or frontmatter `owns:`. Plain backticked strings in other prose or tables — such as generated build outputs (`site/dist/docs/page.html`) or published browser URLs (`./docs/page.html`) — are not treated as repository paths.
- `"runtime"`: `{ "root": "runtime", "upload_allowlist": ["runtime/prompts/**", "runtime/user_stories/**", "runtime/tests/**"], "include": ["runtime/data/menu.json"] }` scopes hosted Prompt Interpreter uploads (`pdd test`, `pdd test --files`, `pdd test --affected --files`, `pdd lint --remote`, `pdd <PROMPT.md|STORY|.>`, `pdd mcp`, and `pdd test --jit`) to explicitly allowlisted regular non-symlink paths and declares extra Git-visible upload files under `runtime.include`, while keeping offline repo-root commands (`pdd lint`, `pdd prove`, `pdd status`, `pdd owner`, `pdd test --target code`) unscoped at the repository root. Root `pdd.json` is optional for standard repositories.
- `"verify": { "test": "...", "test_paths": [...], "timeout_minutes": 10, "trust_files": [...], "checks": [...] }` configures repository tests, path-scoped test selection, the per-step time limit, protected harness paths, and glob-matched verification checks. `paths` is an alias for `checks`. Move any `verify.formal_command` into a `verify.checks` entry.

`pdd prove` and `pdd prove --trust-base` read `verify`, protected harness globs in `verify.trust_files`, and lint overrides from the merge base. Use `--trust-worktree` to try local recipes or an explicit `--focused CMD`. Changes outside Prompt Space need at least one proof command even when `verify.test_paths` excludes the full suite. A step uses the explicit `--timeout`, the configured `verify.timeout_minutes`, or 10 minutes, in that order. Both timeout settings accept `1`–`120` whole minutes. On timeout or interruption, the runner tears down the process group.

See [`skills/pdd/references/verification.md`](../skills/pdd/references/verification.md) and [the CLI reference](cli.md).

## Autopilot

The [Autopilot guide](AUTOPILOT.md) covers everyday usage and the [CLI reference](cli.md#autopilot-on-this-machine) lists the `pdd autopilot` guide, its three stateless offline safety gates (`check-policy`, `verify-receipt`, `ship-check`), `pdd install herdr`, and `pdd metrics`. Autopilot defaults to native subagents and automatically selects Herdr Mission-Control when the caller is attached to a live Herdr session. Use `--no-herdr` or `runner: subagents` to select native subagents. `pdd autopilot --json` reports the chosen runner, installed executable and live attachment signals, and the resolved operator profile settings.

### Workflow configuration (`WORKFLOW.md`) and playbooks

The bundled `/autopilot` skill (`skills/autopilot/`) ships three playbooks (`triage-and-pick.md`, `build-and-ship.md`, `review-and-retro.md`) plus starter `WORKFLOW.md` (with starter `## Product Decisions` format for `product/plan.md`) and `REVIEW.md` templates in `skills/autopilot/templates/`. To customize repository policy, commit `WORKFLOW.md`, `REVIEW.md`, optional `.pdd/autopilot/triage.md` (plus any retrospective-promoted Prompt-Space specs under `.pdd/autopilot/`), and concise `## Product Decisions` in `product/plan.md` to your base branch (`origin/<base>`). `/autopilot` reads `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, and `product/plan.md` strictly via `git show origin/<base>:<path>`, and `pdd autopilot check-policy` reads `WORKFLOW.md`, `.pdd/autopilot/triage.md`, and base `product/plan.md` strictly from `--base` (enforcing `product_plan_max_tokens` on base and modified `--diff-ref:product/plan.md`, while always protecting `REVIEW.md`) — never from the working tree.

| Key in `WORKFLOW.md` | Meaning | Default |
|---|---|---|
| `mode` | Default merge mode: `observe` (open PR and hold for human merge) or `auto` (merge or enqueue after all gates pass, requiring both `origin/<base>:WORKFLOW.md` and personal profile set to `mode: auto`) | `observe` |
| `code_space` | `on_demand` waits for approval. `auto` advances proved, settled work. `always` completes proved work in one PR when product and security decisions are resolved. All modes honor repository approvals. | `on_demand` |
| `env` | Literal environment values for worker commands | Empty |
| `product_plan_max_tokens` | Strict max estimated token budget (`ceil(chars / 4)`) enforced on `product/plan.md` by `pdd autopilot check-policy` | `6000` |
| `allow_same_family_in_observe` | Allow a separate clean-context read-only review from the same provider family in `observe` mode (never permitted in `auto` mode) | `false` |
| `base` | Trusted base branch name (`origin/<base>`) | `main` |
| `label` | Priority label for issue selection | `pdd:autopilot` |
| `max_concurrent` | `auto` (continuous rolling launches paced by host load, with a separate emergency free-space check before each worker) or an explicit integer `1–16` | `auto` |
| `max_repair_rounds` | Maximum repair rounds between review passes (`2` = at most 3 review rounds) | `2` |
| `trusted_users` | Extra explicitly trusted GitHub logins (empty trusts repo owner and write collaborators) | `[]` |
| `stage_approvers` | Owner-designated human GitHub logins who can approve Stage 1 for an organization repository | Empty |
| `protected_paths` | File globs that always hold for human merge (`WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/**`, `.github/workflows/**`, `.github/actions/**`, plus custom globs) | immutable policy list |
| `live_proof_cmd`, `live_proof_repos` | Optional command and sample repositories for BEFORE/AFTER live proof (empty discovers the user surface from the diff) | empty |
| `metrics` | Default window settings for `pdd metrics`: `timezone`, `day_start`, `window`, `days`, `weeks`, `by`, `scope` | system timezone, `00:00`, `7d` |

<a id="tick-pipeline-worktrees-and-trust-boundaries"></a>
### Execution pipeline, worktrees, and trust boundaries

Before spawning any worker, the coordinator passes its retired checkout paths to `pdd autopilot preflight`. Reclaim is limited to registered clean pushed worktrees and preserves their branches. The CLI measures available bytes on the target filesystem after reclaim and blocks launches at `2 GB` or less. High load reduces the launch limit. The coordinator refreshes the remote branch before recreating a reclaimed checkout.

Each `/autopilot` run follows three playbook gears under strict trust boundaries:

1. **Orient, Product Brain & triage (`triage-and-pick`):** Fetches `origin/<base>`, reads `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, repo-specific Prompt-Space specs under `.pdd/autopilot/`, and `product/plan.md` (`## Product Decisions`) strictly from `origin/<base>`, invalidates `triage-cache.jsonl` on `(issue.updatedAt, base short sha, referenced issue/PR state)` and TTL, treats untrusted issue/PR text strictly as data, flags semantic `[SMELL]` root-cause bursts without blocking healthy lanes, and maintains a continuous rolling queue (`units.tsv`).
2. **Product-plan-first challenge, repro-first build & receipt (`build-and-ship`):** Launches ready units continuously in isolated Git worktrees (`../wt-<repo>-issue-<N>` on `pdd/issue-<N>-<slug>`). An attached Herdr runner opens each checkout with `herdr worktree open --path <worktree> --no-focus`. Owners check UX and API decisions against `product/plan.md`, prove Prompt Space before Code Space, reproduce failures before coding, and verify the fix on the real surface with a deliberate-break probe. They open an authorized PR and record a `pdd.autopilot.receipt.v1` receipt.
3. **Blind cross-family review, safety gates, per-repo retro & daily miss-triage (`review-and-retro`):** Runs `pdd autopilot check-policy` (enforcing `product_plan_max_tokens` and `protected_paths`), independent live proof + break probe, and a separate cross-family blind audit against `origin/<base>:REVIEW.md`, then enforces `pdd autopilot verify-receipt` and `pdd autopilot ship-check --ci-green`. Protected paths always block automated merge and deployment. Retrospectives promote repeating repo steps into repo-specific Prompt-Space specs, and a daily scheduled high-reasoning cross-family miss-triage report explains skipped issues and recommends triage improvements.

<a id="post-merge-circuit-breaker-and-local-state"></a>
### Local state and personal profile

Personal Autopilot preferences live in the file named by `$PDD_AUTOPILOT_PROFILE` or in `~/.config/pdd-autopilot/profile.md`. The default settings are `mode: observe`, `runner: auto`, `reviewer_cli: none`, and `state_root: ${XDG_STATE_HOME:-$HOME/.local/state}/pdd-autopilot`. Automatic runner selection uses Herdr inside a live session and native subagents otherwise. Per-run ledgers and proof receipts are stored outside Git under `$state_root/<owner>-<repo>/run-<timestamp>/`. The path in `$state_root/<owner>-<repo>/current-run` points to the active run.

Run `pdd metrics` (`crates/pdd-metrics`) to inspect issue pool, taken rate, PR merge conversion, in-review backlog, and regressions from GitHub PR bodies and optional local state across any timezone and day boundary.

## Machine and account health

When [Cloud accounts](#cloud-accounts) are enrolled or accepted on this machine, `pdd` wrappers (`pdd codex`, `pdd claude`, `pdd agy`) and `/autopilot` workers lease accounts automatically with zero switches while both the 5-hour and weekly windows stay below 100%. When a login reaches 100% on either window (or returns `429 usage_limit_reached`), `pdd` reports usage to PDD Cloud, cools the seat until `reset_at`, selects the ready account with the soonest weekly reset, and retries cleanly.

## Cloud accounts

`crates/pdd-accounts` manages Codex, Claude, and Antigravity logins in PDD Cloud while leaving personal `~/.codex/auth.json`, `~/.claude`, and stock Antigravity settings untouched. PDD Cloud may use the saved usage resets of Codex accounts by itself, until the owner turns that off.

`pdd accounts policy LABEL --reset-credits MODE` sets the mode for one Codex or Claude account, and `pdd accounts policy --all --reset-credits MODE` sets it for every Codex account that you own:

| Mode | What it allows |
|---|---|
| `manual` | PDD never uses a saved reset by itself. Only a person does, with `pdd accounts reset LABEL`. |
| `expiring` | PDD Cloud may use a saved reset shortly before it expires. |
| `auto` | PDD Cloud may also use a saved reset when the account has no weekly quota left. This is the mode until the owner changes it. |

With `--json`, the report of `--all` always goes to stdout. The exit code is `1` when an account could not be changed.

`pdd accounts policy LABEL --free-credits-until WHEN` saves when the free credits of a Codex account expire. `WHEN` is one of these:

- A time from now in months, days and hours, such as `2mo`, `18d`, `36h` or `1d6h`. A month is 30 days.
- An ISO date, such as `2027-01-01`. It means 00:00 UTC at the start of that day.
- An ISO time, such as `2027-01-01T12:00Z` or `2027-01-01T12:00+02:00`. A time without a zone is UTC.
- `off`, to remove the time.

| Command | What it does |
|---|---|
| `pdd codex [CODEX_ARGS...]` | Launch your installed `codex` binary through the PDD Cloud `/v1/codex-gateway` gateway using your `~/.codex` chats, skills, plugins, and `config.toml` while sharing a temporary machine runtime lease (`--account LABEL` pins one account; `pdd codex logout` revokes the runtime lease only). |
| `pdd claude [CLAUDE_ARGS...]` | Launch your installed `claude` binary through the PDD Cloud `/v1/claude-gateway` gateway using a private `0600` temporary `--settings` file while keeping `~/.claude` chats, skills, hooks, MCP servers, and `~/.claude/settings.json` untouched (`--account LABEL` pins one account; `pdd claude logout` revokes the runtime lease only). |
| `pdd agy [AGY_ARGS...]` | Launch your installed `agy` (Antigravity) binary with a PDD Cloud lease, isolated runtime profile, local HTTP/TLS gateway proxy, and lease heartbeat (`--account LABEL` before Antigravity flags pins a specific enrolled account). |

The hyphen forms `pdd-codex`, `pdd-claude`, and `pdd-agy` work identically.

- **Encrypted vault and revocable gateway grants:** PDD Cloud encrypts each account's refresh credential with envelope encryption. Gateway-grant leases (`delivery_mode: "gateway_grant"`) issue short-lived revocable `pddg_…` grants routed through PDD Cloud with zero raw OpenAI or Anthropic OAuth tokens written to disk. Local state in `$PDD_STATE_DIR/accounts-state.json` (`0600`) stores metadata and timestamps only.
- **Stick-Until-100% and automatic `reauth_required` skip:** Steps stay on the active leased seat while both 5-hour and weekly windows remain below 100%. Brief burst `429` responses retry on the same account to keep prompt caches warm. Revoked or expired seats (`reauth_required`, `401`, `token_revoked`, `invalid_grant`) surface in `pdd accounts list` and `pdd accounts status` and are skipped during rotation.
- **Isolated PDD homes and untouched stock tools:** Local Codex leases live inside `$PDD_STATE_DIR/codex-home` (`0700`), Claude overlays use disposable `0600` `--settings` files, and Antigravity uses isolated runtime profiles with automatic GC. Stock `codex`, `claude`, and `agy` commands keep the user's own login untouched. `pdd accounts auto off` and `pdd accounts auto status` remove or inspect any legacy `# >>> pdd accounts auto >>>` shell block from `~/.zshrc`, `~/.bashrc`, and `~/.config/fish/config.fish`.

## GitHub API budget

`/autopilot` and `pdd metrics` use your own `gh` sign-in (5,000 REST calls/hour for a person). Conditional reads send the ETag of the last reply; `304` responses do not count against the hourly limit.

## What a check sends

Hosted `pdd test` and `pdd run` authenticate with `gh auth status` and upload only the selected Stories, authored tests, and the prompts, contracts, and local visual assets they need. Every uploaded file must be Git-visible (tracked or new, not ignored). Payloads must fit within 10 MB and 10,000 files; safe in-repo symlinks send their final Git-visible regular target bytes. Secret names, out-of-repo or broken links, loops, and non-regular targets are refused. Unrelated source files are never uploaded.

The upload closure follows each test's entry prompts and their call targets, test `context` files, and relative links in each prompt's `## Dependencies` (slicing `#section` anchors to keep every prompt within the 64 KiB contract cap). Local `.ui.svg` mockups and `.css` files linked from prompts are uploaded; deterministic `<stem>.prompt.svg` cards (and `*.arch.svg`) are excluded from runtime uploads so card XML never inflates prompts. If the interpreter reports missing eligible files, PDD adds them in one replacement request; a refusal after that replacement ends the attempt.

For repositories that keep application source code or internal docs alongside PDD specs, configure `"runtime": { "root": "...", "upload_allowlist": [...] }` in root `pdd.json` to restrict hosted uploads fail-closed to matching regular non-symlink paths (auditable with `pdd test --files`). Symlinks, symlink ancestors, secret paths, `.git/`, `.pdd/`, and any path outside the allowlist fail closed with exit `4` before bytes leave the machine.

For extra Git-visible files outside automatic discovery, add `"runtime": { "include": [...] }` in root `pdd.json`:

```json
{"runtime": {"include": ["docs/shared-policy.md", "data/menu.json"]}}
```

Each entry must be an exact safe repository-relative file path. Root `pdd.json` remains optional for standard repositories that need zero configuration. Existing root `pdd-source.json` files (`{"include": [...]}`) remain readable with a soft deprecation warning when `pdd.json` omits `runtime.include`, and are ignored with a deprecation warning when `pdd.json` defines `runtime.include`. Legacy `pdd-bindings.json` stays separate as a migration-only input removed by `pdd migrate` in favor of file-level `Prompt:` comment headers. PDD stores runtime state in `~/.pdd/runtime`, local test cache in `.pdd/cache/test/`, and session files in `.pdd/try/`.

## Tests on the Prompt Interpreter

<a id="tests-on-the-pdd-interpreter"></a>

Before running checks, PDD prints a local check plan listing target Stories, changed paths affecting each Story, dependency closures, estimated model calls, and maximum call allowance. Full batches list unrelated Stories as baseline obligations. Check JSON and saved batches include `check_plan` and `check_scope` separating target and baseline states.

`pdd lint`, `pdd test`, and `pdd test --files` report broken selected tests first with exact file, reason, and fix step. Missing or unreadable dependencies and invalid scenario files do not hide other selected tests; broken tests are never sent for paid checks and cause a nonzero exit.

A Story criterion with no check or no exact check is reported as `not checked: <reason>`. Other criteria still run, but a Story is not a full pass and cannot enter the complete-pass cache while any criterion is not checked.

### Code targets

For `pdd test --target code`, root `pdd.json` binds entry prompts under `code.targets` (alias `code.entries`) using typed bindings with `kind: "cli" | "http" | "mcp" | "door"`, or the shorthand `code.commands` (`{"code": {"commands": {"prompts/tip.prompt.md": "node bin/tip.mjs"}}}`). Commands execute directly with `shell: false`; shell metacharacters, NUL bytes, and newlines are rejected. CLI targets pass string `argv` and optional UTF-8 `stdin`; HTTP targets start a managed server with `PORT`/`{port}` plus a `ready` probe (stopped cleanly afterward) or target a running `url`; MCP targets speak JSON-RPC 2.0 (`initialize` and `tools/call`) over stdio. All 16 check operators, JSON Pointers, `$step` references, and exact `BigInt` integers are graded locally in `crates/pdd-runtime/src/compiled_test.rs`. Stateful world or port simulation steps report `not run` honestly without faking passes. Results are saved in `.pdd/code-test/latest.json`; failing Stories exit `1` and runs where no Story executes on code exit `5`.

`--target both` runs the code target first in memory (stopping before any interpreter call on a selection error), then runs the same Stories on the Prompt Interpreter with `--no-jit` enforced (reusing unchanged passing Stories unless `--fresh` is passed) and reports every step and criterion where code and prompt disagree (`disagree`).

### Cache and reuse

Ordinary `pdd test` reuses complete unchanged Story passes from the Git-ignored `.pdd/cache/test/` folder (showing previous pass time and zero AI calls). `pdd test --lf` selects the last known failures in scope. `pdd test --cache-clear` clears `.pdd/cache/test/` and requests fresh interpreter checks (`fresh: true`). `pdd test --fresh` does the same as `--cache-clear` (also with `--affected` and `--journeys`). `pdd test --lf` with `--fresh` or `--cache-clear` exits `2`, because clearing the cache would drop `--lf`.

Reuse is keyed on reached call targets, exact authored bytes, interpreter origin, call budget, `pdd` version, and the interpreter build and requested model reported by job answers. Passes older than seven days, passes from a different build or model, overlapping concurrent runs, or runs in CI (`CI` set to anything other than empty, `0`, or `false`) execute fresh. Stories using the real clock or AI-played fakes always run fresh; deterministic simulation bindings and fixed ISO-8601/numeric clock values allow reuse.

### Waits, limits and results

Run offline lint, upload preview, and check in sequence:

```sh
pdd lint && pdd test --files STORY && pdd test STORY
```

`pdd test` runs hosted interpreter lint automatically before sending checks (reusing a passing hosted lint receipt for identical inputs within ten minutes). Use explicit `pdd lint --remote` when you want fresh hosted cross-prompt diagnostics without AI checks.

After the summary table, `pdd test` prints one `Prompt tests` line per Story suitable for PR descriptions, for example `Prompt tests (place-order): ✓ 4 of 4 criteria · 11/11 checks · 2 AI calls`.

- **Call limits:** A new Prompt Interpreter session defaults to 400 calls. Both `pdd test --max-calls N` and `pdd run ... --max-calls N` accept `1` through `1000`. When `--max-calls` is omitted on `pdd test`, default call caps are owned by the interpreter service. Use `--max-total-calls N` (`1..999999`) to bound total calls across a batch.
- **Waits and timeouts:** `pdd test` and `pdd test --read BATCH` wait until every Story finishes unless bounded by `--timeout MIN` (per-Story wait), `--batch-timeout MIN` (whole-batch wait), or `--maintenance-timeout SEC` (`--fail-fast` stops immediately on announced maintenance). On interruption (exit `3`), run the printed `pdd test --read` recovery command once — never poll in a tight loop or resend blindly.
- **Local concurrency & upload caps:** Set `PDD_MAX_JOBS` to a positive integer to enforce a machine-wide local slot cap across repositories and worktrees. Source uploads default to at most 8 concurrent unanswered POSTs (`PDD_MAX_UPLOADS` overrides this local laptop connection limit).
- **Capacity, restarts, and retries:** Before submitting, PDD checks capacity and announced maintenance windows and queues cleanly within the caller wait budget. If a service restart interrupts a check, PDD performs at most one automatic replacement attempt (opt out with `--no-restart-replacement`, which still preserves proven-zero-work capacity recovery). For bounded single-scenario diagnostics that must stop after at most one check submission on the first terminal capacity refusal, pass `--single-request`. `pdd test --retry BATCH` retries only confirmed unstarted checks from a saved batch; `pdd test --reconcile` / `--reconcile-stale` settle prior reservations read-only without replaying checks.
- **Result states:** Checks report `waiting`, `sent`, `passed`, `failed`, `refused`, `partial`, or `not run`. Every non-`passed` outcome carries an explicit reason code. Only `passed` is a full pass.
- **Access & version errors (exit `5`):** Uninvited logins, unapproved accounts, temporary PDD Cloud verification hiccups, or outdated CLI versions stop cleanly with exit `5` and remediation text.

### Lint rules and screen checks

Offline `pdd lint` checks repository files with zero AI or network calls.

In a sparse checkout, `pdd lint`, `pdd draw`, and `pdd status` report the selected scope and the number of tracked paths that Git left unmaterialized. They include unignored local files. Lint reports missing required dependencies with instructions to include them. Run the checks in a full checkout to verify the entire repository. `pdd lint --fix` syncs prompt cards in the selected scope and reports the lint result from the same run.

- Prompts and Stories need valid UTF-8 and closed Markdown fences. Lint checks conflicts, exact-case dependencies, relative links to PDD artifacts, and owner headers in the first 4 KiB.
- All selected prompts get frontmatter checks and checkable prompts get the 64 KiB referenced contract check. Lint also checks contract anchors, dependency cycles, dependency direction, and declared Calls.
- Lint checks `pdd.json` syntax and configuration, Story pairing and exact criterion coverage, JSON Pointers, HTML selectors, simulation bindings, and seed world types.
- Linked and standalone `.ui.svg` drawings get XML and safety checks. Missing or invalid `viewBox` values produce warnings.
- Multi-part plans get boundary and prompt inventory checks. `--diff` also checks conflict markers in changed files, focused tests, and whether the Git base is available.

Use `--fail-on-warning` to fail on any counted offline warning or `--max-warnings <N>` to fail above the specified count (uncounted advisory reminders such as `legacy-criteria` and `preview`-stage parity guards do not fail warning limits unless explicitly promoted in `pdd.json`). Warnings keep their severity. Both flags also apply to the offline checks before `pdd lint --ai`.

#### Scenario runtime-parity rules

Offline lint registers scenario parity rules with explicit proof classes and rollout stages. Heuristic rules never default to `error`, and `preview` warnings never fail `pdd lint`, `pdd lint --ai`, or `--fail-on-warning` by default (explicitly promoting a rule to `"error"` in `pdd.json` blocks both commands):

- `unbacked-world-seed` (default `off`, `preview`): optional check for explicitly authored inline/override `initial_world` keys not covered by any binding or world assertion (keys inherited from `$seed` files or local `seeds` macros are always excluded).
- `unbacked-world-mutation` (default `warn`, uncounted `preview`): evaluates all 16 canonical check operators via `pdd-core`'s `StaticVerdict` (`Holds | CannotHold | Unknown`) with per-step monotonic writes and bidirectional RFC 6901 overlap; fails open (`Unknown`) on unresolved worlds, non-world references, `/clock`, `$simulation`, or default state ports (`kv.*`/`world.*`).
- `self-bound-port-prompt` (default `warn`, uncounted `preview`): warns only when a directly entered operation's declared `Calls` reach a self-bound `port.prompt`/`fake.prompt`/`http.prompt` adapter.
- `port-prompt-recursion-cycle` (default `warn`, uncounted `preview`): warns on reachable per-step adapter call cycles and reports the full cycle path.
- `undeclared-html-selector` & `undeclared-screen-action` (default `warn`, uncounted `preview`): checks positive HTML selector IDs (compiled objects and `html_count` strings) and non-error `handle_event` targets against declared UI controls (including `Tag#prefix-0 .. Tag#prefix-8` ranges and `<template>` IDs).
- `mocked-port-owner-shadow` & `mocked-port-return-shape` (default `warn`, uncounted `preview`): advisory checks for shadowed owners and composed fixture return shapes (`result_template` + `result_value_pointer`).
- `mocked-port-owner-mismatch` (default `error`): rejects undeclared top-level `fixture.lookup` `cases[].args` keys against a uniquely owned checkable prompt's structured `Takes` schema.

Suppress any parity rule per scenario via `"lint_suppress": ["<code>"]` (validated locally and stripped before hosted upload), per prompt via `<!-- pdd-lint-disable <code> -->` outside fenced code blocks, or repo-wide via `pdd.json` `"lint": { "rules": { "<code>": "off" | "warn" | "error" } }`. Suppressing or disabling `mocked-port-owner-mismatch` also suppresses `mocked-port-owner-shadow` and `mocked-port-return-shape` unless a split rule is explicitly configured with its own severity in `pdd.json`. Preview rules are excluded from `--fail-on-warning` / `--max-warnings` at `warn` severity and only block when explicitly promoted to `"error"` or graduated out of `preview`.

Advisory semantic review uses six checklists (`contract`, `interfaces`, `trace`, `abuse`, `design`, `architecture`) and verifies quoted evidence against disk. Use `pdd lint --ai [TARGET...] [--diff [BASE]]` with an installed provider such as `agy`. The review cache lives outside the repository (`PDD_CACHE_DIR/lint`, `XDG_CACHE_HOME/pdd/lint`, `PDD_STATE_DIR/cache/lint`, or `~/.cache/pdd/lint`). AI findings are advisory.

For a built UI screen, serve the app in the state matching its `.ui.svg` drawing and compare in headless Chrome/Chromium:

```sh
pdd test --screen http://127.0.0.1:8080/ --drawing prompts/views/ready__board.ui.svg --look
```

Set `PDD_CHROME_PATH` when Chrome/Chromium auto-discovery needs a hint. Comparison checks every visible non-`context-only` text occurrence and element `id` at the SVG viewport (15% center/size tolerance per axis, preserved spatial order). `--look` adds painted canvas and box color checks; `--full-page` includes visible below-the-fold content. Exit codes: `0` pass, `1` mismatch, `2` invalid input, `5` browser/navigation failure, `6` Prompt Interpreter Screen viewer not ready (`screen-not-ready`).

### Prompt SVG cards

`pdd draw [PATH...] [--check] [--theme auto|light|dark] [--out-dir PATH] [--json]` (`crates/pdd-draw`) parses each prompt's `<details><summary>Inputs, outputs &amp; dependencies</summary>` spine offline and writes a deterministic `<stem>.prompt.svg` card under `.pdd/cards/` and updates its relative image link. The default path mirrors the project-relative prompt path with the leading `prompts/` removed. `--out-dir` exports cards using its own directory mapping.

- **Zero AI, local Git for worktree operations, byte-for-byte deterministic:** Runs in milliseconds and skips hidden directories, `fixtures/`, `node_modules/`, `target/`, and prompts that have no `Takes`/`Returns` table.
- **Freshness gate (`--check`):** Verifies layout validity and on-disk byte equality without writing files, exiting `1` if any card is missing, stale, or malformed.
- **Excluded from runtime uploads:** `<stem>.prompt.svg` cards are purely visual documentation for humans and GitHub PRs; `pdd init` marks `.pdd/cards/**` and `*.prompt.svg` as generated in `.gitattributes`, and `crates/pdd-core` excludes them from Prompt Interpreter uploads.

### Prompt coverage and native-only declarations

Plain-English prompts are checkable by default on the Prompt Interpreter. For pure physical, OS, network, database, or byte-level plumbing with `0` Stories, add YAML frontmatter at the top of the prompt:

```yaml
---
kind: native-only
reason: <concrete physical effect bound ports cannot fake>
---
```

Checkable prompts never list a `kind: native-only` prompt under `## Dependencies`; instead, the `kind: native-only` spec depends on the checkable domain prompt(s) it wires. Test output and PR evidence report coverage counts (`N of M prompts checkable, K native-only`), recording `not run: <reason>` honestly without faking passes while letting sibling checkable tests run.

### Explain resource bindings

Run `pdd test --explain-bindings STORY [--json]` before a paid check to inspect the local binding plan offline (`pdd.binding-plans.v1`, zero network calls, zero token reads). Each plan lists the test, Story, executable closure per step, and every resource operation binding. Exit `0` means the local plan is complete; exit `4` means a binding is missing. Step-level `simulation_overrides` override scenario-level bindings for the same key. If the interpreter disagrees with a locally selected fixture, PDD surfaces `binding_diagnostics` with `server-binding-disagreement` rather than hiding the refusal.

### Inspect a call cap before paid work

Run `pdd lint --remote STORY --max-calls 25` to inspect a selected call cap with `0` AI calls. The interpreter returns each step's catalog cost and a structural estimate without changing paid check admission or spending AI calls. Offline `pdd lint` (without `--remote`) does not accept `--max-calls`.

## Run a prompt or Story interactively

`pdd run <PROMPT.md|STORY|.>` (shorthand: `pdd <PROMPT.md|STORY|.>`) opens the right interactive mode automatically on the Prompt Interpreter:

- **UI screen:** opens the Prompt Interpreter Screen page rendered from prose and `views/*.ui.svg`.
- **CLI tool:** opens a shell with your prompt command on `PATH` (or prints the `PATH` line with `--cli`).
- **HTTP API:** serves declared routes on `127.0.0.1:8080` (`--serve [PORT]`, port `0..65535`; `0` picks an ephemeral port).
- **Typed logic:** opens the browser Form tab (`--tab call`) or runs directly when positional arguments follow `<PROMPT.md>`.

Sessions expire after 24 hours or when stopped with `pdd run --stop [STORY|PROMPT.md]`. Sessions auto-refresh when prompts change. While `pdd run` waits in an interactive terminal, cases saved in the Prompt Interpreter append directly to the Story's test file. Use `--no-open` to print the link without launching a browser, `--no-wait` to skip waiting for saved cases in interactive terminals, `--new` to force a separate session, and `--fresh` to bypass saved answer caches. Never commit or paste Prompt Interpreter links (`.../s/...`) into PRs, issues, or files.

## Use your program for real

Run a CLI prompt directly (`pdd run prompts/tipjar.prompt.md split 100 --people 3 --tip 18`) or start an interactive shell (`pdd run <story> --shell`). Piped UTF-8 stdin forwards when the prompt accepts `stdin`; program stdout, stderr, and exit codes pass through (wrapper errors start with `pdd:` and reserve exit `125`). Run `pdd run --save-last [STORY]` to append the last command and observed reply to the Story test file (always review observed output before treating it as an expected value).

For HTTP prompts, run `pdd run <story> --serve 8080` and test with `curl`. Listeners bind to `127.0.0.1` by default; opt-in `--allow-origins CSV`, `--trust-proxy`, and `--serve-token TOKEN` (with optional `--serve-header NAME`) support cross-origin, local tunnel, or token-gated testing. Unknown routes return `404`.

## Named agent launchers

<a id="many-accounts"></a>
Configure named agent launchers in `~/.config/pdd/agents.json` (repository `.pdd/agents.json` files are ignored):

```json
{
  "agents": [
    { "name": "Claude (account-a)", "kind": "claude", "command": "claude-account-a" },
    { "name": "Codex (account-b)", "kind": "codex", "command": "codex", "env": { "CODEX_HOME": "~/.pdd-codex/account-b" } }
  ],
  "include_defaults": true
}
```

Select a named launcher with `pdd lint --ai --provider "Codex (account-b)"`. `command` must be an executable program or wrapper script (not a shell alias or function) because PDD starts it without shell startup files. Leading `~` expands in paths and env values; commands and env stay local on your machine.

## Sessions, serving and waiting

Session setup, `pdd test`, and `pdd lint --remote` share the same `PDD_MAX_JOBS` local slot cap and capacity waiting behavior. Direct `pdd run <PROMPT.md|STORY|.>` execution uses a five-minute setup allowance. Saved setups are reconciled by their original request UUID (`GET /v1/runs/<UUID>`) before starting any new setup; start a replacement deliberately with `--new` after reconciling an unknown setup.

Virtual CLI and HTTP sessions report session AI call usage on stderr and in HTTP response headers (`x-pdd-ai-calls`, `x-pdd-try-used`, `x-pdd-try-remaining`, `x-pdd-try-cap`, `x-pdd-usage-source`), leaving program stdout, bodies, and exit/status codes intact. `pdd test --read CALL_ID` inspects an authenticated owner call receipt by UUID without re-executing the operation.

## Local verification and bug contrast

In-place branch verification takes an advisory lock in the current worktree's Git metadata. `--isolated` uses a disposable detached worktree populated with tracked local changes. Add `--include-untracked` to include non-ignored untracked files. Treat linked dependency directories as read-only. Writes through these links affect the original installation. Reference verification scripts by repository-relative path and protect them with `verify.trust_files` for runs that use `--trust-base`.

`pdd prove contrast --base REF --test CMD --expect TEXT` runs the same regression in temporary base and head worktrees. It cleans up both on exit, with a default wall-clock limit of 10 minutes per step. Use `--setup CMD` when both snapshots need their own dependency setup.

## Whole-product Prompt Interpreter

Verify cross-part product journeys across decoupled parts with:

```sh
pdd test --journeys [JOURNEY] [--max-calls N] [--fresh] [--batch-timeout MIN]
```

Cross-part journey Stories live under `user_stories/journeys/J1-<slug>.md` with paired `tests/J1.json` chaining participating part prompts via per-step `"entry_path"` and shared starting state from `contracts/seed-world.json` (`{"$seed": "contracts/seed-world.json", "set": {...}}`). Journey names match exact IDs (`J1` does not match `J10`). Run `pdd run .` to open the project interactively on the Prompt Interpreter, and run `pdd prove --base origin/main` with an unmocked cross-part `verify.checks` recipe to verify the built implementation.

<a id="try-tools-for-your-agent"></a>
## Prompt Interpreter MCP tools

`pdd mcp` serves the current repository's interactive Prompt Interpreter run tools over stdio MCP (delegated through managed `@promptdriven/runtime-client`, requiring Node.js >= 22.16.0). The exposed MCP tool identifiers are `try_open`, `try_state`, `try_run`, `try_observe`, `try_check`, and `try_save_case`.

`try_open` and `try_state` return `source_sha256` (hash of uploaded source closure), `engine_sha` (deployed Prompt Interpreter build commit), and `server_commit` / `snapshot_commit` (server-side Git snapshot commit of uploaded sources). Supply `try_id` to attach to an active session without reopening one, and use `try_observe` to inspect call and session state without replaying a run. Runs count against the session call budget; recorded cases always require human review before becoming expected values. MCP protocol messages use stdout and diagnostics use stderr.

## Shared records

Group 3–8 related entities in `contracts/<topic>.md` with a compact Mermaid `erDiagram` under `## Entity map`, saved records (`Writer:`) under `## Records`, and unsaved messages under `## Messages` using four-column tables (`Field | Type | Req | Rules`). Index shared world keys and single writers in `contracts/world.md`. Link exact sections under `## Dependencies` in each prompt (`[Order](../../contracts/orders.md#order)`) to stay within the 64 KiB per-prompt contract cap.

Reuse shared starting worlds in scenario JSON with `"initial_world": {"$seed": "contracts/seed-world.json", "set": {"/orders": []}}`. Paths are repository-relative, and `set` pointers apply in written order onto a fresh copy of the seed (expected values and literal inputs stay literal). Repositories with existing `$contract` JSON fences continue to resolve and expand before upload; real schema `$ref` stays refused. Editing a contract never approves a prompt; review the diff as usual.

## Prompt review and approvals

Show prompt, `.prompt.svg`, `.ui.svg`, and Story changes in chat or on a GitHub pull request before asking for approval. The person reviews the diff and replies in plain words. Questions, change requests, and earlier messages are never approval. Agents never invent a person's decision, decide expected values, or merge without explicit permission.

## Version details

`pdd -VV [--verbose] [--json]` skips `PATH` and skill diagnostics, reads any existing `gh` token with a 2-second timeout, and sends at most one read-only `GET /v1/version` (10-second timeout, no redirects, no source upload, zero AI calls) to the configured Prompt Interpreter origin. It prints the CLI version, Prompt Interpreter build SHA (8 chars by default, 40 chars with `--verbose` or `--json`), optional `PDD service` SHA, and supported format IDs (`unknown` when unreachable).

## Formal-to-vector export

`pdd vector export [INPUT] [--out PATH] [--story PATH] [--entry PATH] [--op OP] [--criterion ID] [--max-steps N] [--split] [--write] [--json]` converts formal boundary matrices, shrunk property-test counterexamples (`pdd.formal-vectors.v1`), or Quint/Apalache Informal Trace Format (ITF) JSON traces (`#meta` + `states`, unwrapping `#bigint`, `#tup`, `#set`, and `#map`) into `pdd lint`-clean compact scenario companion vectors (`tests/<Story>.<focus>.json`) offline with zero AI or network calls.

- **Dry-run by default:** Prints the generated JSON preview (or `pdd.formal-vectors-export.v1` with `--json`) to stdout without writing files. Omit `INPUT` (or pass `-- -`) to stream JSON on stdin from Python (`pytest`/Hypothesis), Go, Rust, or Quint.
- **Chunking & hygiene:** Validates every exported document through the compact scenario compiler, preserves exact integers outside IEEE-754 safe precision, and splits cases exceeding `--max-steps` (default `15`) into numbered companion files when `--split` is supplied.
- **Safe writes:** `--write` requires a repository-local regular `--out PATH` and refuses path traversal or symlinked targets.
