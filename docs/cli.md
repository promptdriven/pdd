# CLI reference

This page lists every command of pdd 0.1.56, as `pdd --help` and `pdd <command> --help` show it. The command tables below are generated from `PUBLIC_COMMAND_MANIFEST` (`src/command-catalog.mjs`) by `node scripts/generate-cli-docs.mjs` and verified by `test/docs-commands.test.mjs` (`node scripts/generate-cli-docs.mjs --check`).

You need the pdd command for local inspection (`pdd status`, `pdd files`, `pdd owner`, `pdd update`, `pdd lint`, `pdd prove`), remote checks and direct prompt execution (`pdd test`, `pdd lint --remote`, `pdd <PROMPT.md|STORY|.>`), and headless Autopilot issue runs (`pdd autopilot`). Install the single `/pdd` skill globally with `pdd setup` (or `npx skills add promptdriven/pdd -g`), and set up each repository once with `pdd init`. For sessions that your agent drives, use the Try tools in `pdd mcp`. Call the skill with `$pdd` in Codex or `/pdd` in Claude Code (or ask for it by name). See [Install](USAGE.md#2-install).

Typing `pdd check`, `pdd try`, `pdd simulate`, `pdd sim`, `pdd workflow`, or `pdd approve` runs nothing and prints what to use instead.

## Set up your machine and repo

<!-- BEGIN GENERATED: cli-commands:setup -->
| Command | What it does |
|---|---|
| `pdd setup [--yes] [--skills-dir PATH] [--upgrade]` | Install or refresh global PDD skills (~/.agents/skills, ~/.claude/skills, ~/.gemini/config/skills; plugin-aware for Claude Code; or custom PATH with --skills-dir), remove retired PDD skills, and offer Prompt Interpreter MCP registration for detected Codex, Claude Code, Gemini and Antigravity configs. Never edits repositories or Autopilot settings. Pass --yes to register previewed MCP tools without prompting, or --upgrade to sync skills and refresh only already-registered stale MCP entries silently. |
| `pdd init` | Add or refresh the 4-line PDD block in this repository's CLAUDE.md (else AGENTS.md) and report detected language and test command; never edits root .gitignore. |
| `pdd status [PATH...] [--changed] [--json]` | Show a compact offline overview of prompts, Stories, tests, file ownership and the pdd.json Feature Map; --changed inspects branch-diff and working-tree changes. No network or AI calls. |
| `pdd files [--json]` | List prompts, Stories, tests and refusal reasons; no network calls. |
| `pdd owner PATH... [--json]` | Show which prompt owns each file, from pdd-bindings.json and top-of-file Prompt / Generated from headers; reads local files only. |
| `pdd update [FILE...] [--from RANGE] [--branch] [--all] [--check] [--json]` | Inspect changed code files against their owning prompts and changed symbols using local Git and working files only (read-only, zero AI calls). Use --branch to diff from merge-base(defaultBranch, HEAD), --all for all mapped files, and --check to fail on drift. |
| `pdd upgrade [--main]` | Upgrade a user-owned global npm @promptdriven/pdd installation from npm (with GitHub tag fallback, or pinned main commit with --main) and refresh installed user PDD skills. |
| `pdd doctor [--json]` | Run read-only health checks for Node, competing pdd installs, login-shell PATH splits, agent skills, MCP configs, and gh sign-in. Exits 0 when healthy, 1 when actionable issues are found. |
<!-- END GENERATED: cli-commands:setup -->

`pdd setup` copies the bundled `/pdd` skill to `~/.agents/skills` (Codex and Gemini CLI), `~/.claude/skills` (or `$CLAUDE_CONFIG_DIR/skills` when it is an absolute path, cleaning retired PDD skills and symlinks and skipping duplicate `/pdd` copies when Claude Code already has the PDD plugin installed in `installed_plugins.json`), and `~/.gemini/config/skills` when Antigravity (`agy` on PATH, `~/.gemini/antigravity-cli`, `~/.gemini/config/mcp_config.json`, or existing PDD skills in `~/.gemini/config/skills`) is present. Pass `--skills-dir PATH` to target a custom skill folder instead of the default roots. Setup also updates existing PDD-managed folders in `~/.codex/skills` and `$CODEX_HOME/skills`. After an update of the pdd command, `pdd setup`, `pdd upgrade`, and the once-per-version automatic sync on normal `pdd` commands recognize real PDD-managed folders carrying `.pdd-skill.json` or `pdd-skills:` frontmatter, replacing older or same-version differing copies with a `.pdd-skill.json`-marked copy, adding missing bundled skills, removing PDD-managed retired skills (`pdd-autopilot`, `pdd-check`, `pdd-merge`, `pdd-setup`, `pdd-prompting`, `pdd-small-change`, `pdd-bug`, `pdd-feature`, `pdd-product`, `pdd-graph`), and unlinking retired symlinks that are dangling or point into another user agent skill directory. Do not hand-edit PDD-managed folders because updates replace managed copies; folders lacking both `.pdd-skill.json` and `pdd-skills:` frontmatter, symlinks into developer git checkouts, and unrelated custom skills are never modified. When `pdd --version` or `pdd setup` reports older or retired skills, it names each affected skill and advises `pdd setup` for user folders (or `npx skills add` for project folders). Discovery commands (`pdd files`, `pdd status`, `pdd owner`, default `pdd lint`) make no network calls and write nothing to the repository (`pdd lint --local` may still save local assessment state under `$PDD_STATE_DIR` when assessing scenario JSONs).

Setup shows a compact per-agent summary of planned PDD MCP configuration changes for the Codex, Claude Code, Gemini CLI and Antigravity (`agy`) agents it finds, then asks once (`[y/N/d]`, where `d` prints the exact raw TOML/JSON preview before confirming). Passing `--yes` applies the planned MCP configuration without asking; passing `--upgrade` refreshes only already-registered stale PDD entries silently and skips unregistered agents; without `--yes` in a non-interactive terminal, MCP registration is skipped safely. Existing empty or whitespace-only JSON agent config files are initialized cleanly as `{}` while preserving file permissions. Registrations pin this running pdd executable, so another installation earlier on PATH cannot receive its tools, and stale PDD entries are updated in place while preserving custom keys, unrelated servers and formatting. Codex uses `$CODEX_HOME/config.toml` (default `~/.codex/config.toml`) and `mcp_servers.pdd` with `default_tools_approval_mode = "approve"`. Claude Code uses `mcpServers.pdd` in its configuration; Gemini CLI uses `mcpServers.pdd` in `~/.gemini/settings.json` with server trust (detected via `settings.json` or `gemini` on PATH); Antigravity uses `mcpServers.pdd` in `~/.gemini/config/mcp_config.json` (detected via `mcp_config.json`, `~/.gemini/antigravity-cli`, or `agy` on PATH). Each entry runs `pdd mcp`. A symlinked agent config is skipped with a warning and exit 0, and a failure in one agent does not block registering healthy agents.

Setup also reports PATH conflicts, competing `pdd` installs across version managers (Volta, nvm, fnm, mise, asdf, pnpm, Homebrew, global npm, Python/conda/uv/pipx), and login-subshell (`zsh -lc` / `bash -lc`) PATH splits with single-command cleanup suggestions. When PATH and installs are clean, setup stays quiet. `--version` preserves its version-only stdout and fast local PATH check without spawning login shells; PATH diagnostics go to stderr.

`pdd doctor [--json]` runs a read-only host health check without creating or modifying any files in `$HOME` or the repository. It checks five areas:

1. **CLI & Node runtime:** running `pdd` version, install kind, binary path, and Node.js version (`>=22.16.0`).
2. **Installs & shell PATH:** all `pdd` executables across `PATH`, Volta, nvm, fnm, mise, asdf, pnpm, global npm, Homebrew, and Python/conda/uv/pipx (deduplicated by realpath, Volta shims, and pnpm wrappers), plus login-subshell (`zsh -lc` and `bash -lc`) parity with exact single-command cleanup hints.
3. **Agent skills:** checks `~/.agents/skills`, `~/.claude/skills` (or `$CLAUDE_CONFIG_DIR/skills`, respecting Claude Code plugin installs), `~/.gemini/config/skills`, and `~/.codex/skills` (plus `$CODEX_HOME/skills`) for current, missing, stale, or retired PDD skills.
4. **Agent MCP configs:** read-only inspection of detected Codex, Claude Code, Gemini CLI, and Antigravity MCP config files for missing entries, stale paths pointing to another `pdd` install, 0-byte or malformed JSON/TOML, and symlinks.
5. **GitHub CLI (`gh`):** bounded read-only sign-in check for hosted interpreter runs (advisory only so offline/local setups stay healthy).

`pdd doctor` exits `0` when all required checks pass (optional advisories such as `gh` sign-in or intentional symlinked MCP configs stay exit `0`), exits `1` when actionable issues are detected (incompatible Node, competing or shadowed installs, login-shell PATH splits, missing/stale/retired skills, or missing/stale/broken MCP configs), and exits `2` on invalid arguments. Pass `--json` for structured `pdd.doctor.v1` JSON output on stdout.

`pdd init` sets up the current repository without touching user-global skills, MCP config, or root `.gitignore` (`.pdd/.gitignore` is written automatically whenever `.pdd/` is created). It preserves existing line endings (LF or CRLF), follows in-repo symlinks such as `CLAUDE.md -> AGENTS.md` cleanly while refusing out-of-repo symlinks, and detects project stack and test commands so the agent can start immediately.

## Inspect authored files

`pdd files [--json]` lists prompts, Stories, tests and refusal
reasons. It reads working files only. It does not sign in, call the interpreter,
or edit files. It works from any folder in a Git repository.

The reader expands `$contract` references and preserves numeric JSON tokens for
lint and test.

The JSON result has `schema_version: "pdd.files.v1"` and arrays `prompts`,
`stories`, `tests`, `orphans`, `refusals` and `warnings`. Paths are relative to the
repository root. Prompt rows include `has_interface`, resolved `references`,
paired `stories` and `tests`, and `refusals`. `has_interface` is null when a
source/reference failure prevents reading the interface. Story rows list their tests. Test
rows list every conflict member in `files`, their name-matched `stories`, reached
`prompts` and preflight `refusals`. Each refusal gives `path`, `code`, `section`
and `message`, plus a fix `hint` when available. No interface kind is inferred.

The list uses the same workspace limits, fixture exclusions and Story/test name
rule as an all-Story check. Missing tests and orphan JSON files are visible.
Inspection returns exit 0 when it can produce the list, including when files
have refusals. Exit 0 is not a lint or test pass. Root/configuration failures
return an error. `pdd test --files` remains the exact upload-file preview for a
selected check.

## Find the prompt that owns a file

`pdd owner PATH... [--json]` shows which prompt owns each file. It reads local
working files only. It does not sign in, call the interpreter or change a file.
PATH is relative to the current folder and must be inside the repository. The
file does not need to exist: a prompt is written before its code.

pdd reads two explicit ownership records, in this order:

| Source | Record | Certain |
|---|---|---|
| `binding` | An entry of the root `pdd-bindings.json` with `module` PATH and a `prompt` | yes |
| `header` | A `Prompt: PROMPT` or `Generated from PROMPT` comment line (`//`, `#`, `--`, `/* ... */`, `<!-- ... -->`, MDX `{/* ... */}`, or YAML frontmatter `prompt:`) in the first 4 KiB of the file ([header form](../skills/pdd/references/prompting.md#2-100-truth-rule-top-of-file-headers-and-hybrid-brownfield-prs)) | yes |

Prose mentions and filename stem matches never claim ownership: when no binding or header exists, pdd reports `owner: null`, `owners: []`, `source: null`, `certain: true`, and prints an advisory `note` suggesting an explicit `// Prompt: ...` header or `pdd-bindings.json` entry when a prompt mentions the path. The answer is `certain: false` when a binding or header names a prompt that does not exist, when `pdd-bindings.json` cannot be read and no owner is found, or when the file cannot be read and no binding names a prompt.

```text
src/runner.mjs: prompts/cli/runner.prompt.md (header)
src/queue.mjs: no owner
  hint: prompts/cli/queue.prompt.md mentions this path; add `// Prompt: prompts/cli/queue.prompt.md` or a pdd-bindings.json entry to claim ownership
src/rules.mjs: prompts/cli/rules.prompt.md (header)
  prompts/cli/rules.prompt.md header hash is stale (OLD); current is NEW
docs/guide.md: no owner
```

With `--json`, pdd prints `{"schema_version":"pdd.owner.v1","files":[...]}`. Each
row has `path`, `owner` (the first owner or null), `owners` (every owner: binding
first, then headers in line order), `source`
(`binding`, `header` or null), `certain`, `note` (empty when there is
nothing to add) and `headers`.

`headers` has one row for each provenance header of the file: `prompt`,
`sha256` (the header's hash or null), `expected` (the prompt's header hash, or
null when the prompt is not available), `state` and `legacy`. The header hash
is the SHA-256 of the prompt's behavior text: for a plain prompt, the prompt
text itself; when an embedded Runtime interface JSON block is present, the prompt
with `status` and `prose_sha256` taken out and that JSON written without white
space.

| `state` | Meaning |
|---|---|
| `current` | The hash is the prompt's header hash. |
| `current` with `legacy: true` | The hash is the SHA-256 of the whole prompt file. pdd accepts this form for compatibility and marks it `legacy: true`. Write the expected hash for a canonical header. |
| `stale` | The prompt changed after the header was written. Check that the file follows the prompt, then write the expected hash. |
| `none` | Canonical path-only header without a hash. |
| `unknown` | The named prompt is not available. |

The text form adds one line only when a header carries a `stale` or whole-file
`legacy` hash, showing the expected hash; canonical path-only headers (`none`)
add no extra line. `pdd owner` does not rewrite headers. The command returns 0 when it can answer, also for an uncertain
or missing owner. When a prompt claims ownership of a test file (`test/**`,
`tests/**`, `*.test.*`, `*_test.*` or `test_*.*`), `pdd owner` writes a
non-blocking warning on `stderr` and keeps exit code 0 and `stdout` unchanged.
It returns 2 outside a Git repository or for a PATH outside it.
Code replay and the `pdd test` check plan use the binding and header records
only.

## Inspect changed code files against owning prompts

`pdd update [FILE...] [--from RANGE] [--branch] [--all] [--check] [--json]`
inspects changed code files against their owning `.prompt.md` contracts using
local Git metadata and working-tree files only, with zero AI subprocesses, zero
network or interpreter calls, and zero file writes.

Choose one scope:

- Pass explicit repository-relative `FILE...` paths to scope strictly to those
  files.
- Pass `--from RANGE` (`<base>..<head>` or `<base>`, meaning `<base>..HEAD`) to
  scope strictly to files touched in that Git diff range.
- Pass `--branch` to diff from `merge-base(defaultBranch, HEAD)` against the
  working tree.
- Pass `--all` to inspect all prompt-mapped files in the repository.
- Omit all scope flags to inspect staged, unstaged, and untracked non-ignored
  changes in the current working tree (automatically widening to `--branch` on
  clean committed feature branches, or to `--all` during `--check` whenever no
  owned modules or prompts are in scope).

`pdd update` is strictly read-only and writes zero sidecar files or prompt
edits. It maps each touched file through `pdd owner` (`pdd-bindings.json` and
`Prompt:` / `Generated from` headers), groups owned modules by owning
`.prompt.md` with `+added/-removed` diff stats and changed exported/top-level
symbols, and lists genuine unowned product source files separately (excluding
tests, docs, user stories, prompts, dotfiles/dot-directories, configs,
manifests, lockfiles, and configured workspace ignores) without fabricating
ownership.

- Default: print each affected prompt's status (`current`, `reconciled`,
  `changed`, `prompt-changed`, `prompt-stale`, or `deleted`), diff stats,
  changed symbols, and advisory reminders for code-only (`changed`) or
  prompt-only (`prompt-changed`) edits without writing files; exits 0. Use
  `pdd status --changed` for the same overview alongside the Feature Map.
- `--check`: read-only structural check that exits 1 only on broken ownership
  links (a missing or unreadable owning prompt, invalid prompt path, misplaced
  test prompt, dangling deleted binding, or a legacy `(sha256: ...)` header
  whose hash disagrees with its prompt). Path-only `Prompt:` headers,
  `pdd-bindings.json` bindings, co-changed code and prompt pairs (`reconciled`),
  code-only edits (`changed`, printed with an advisory reminder to verify the
  owning prompt), and prompt-only edits (`prompt-changed`, printed with an
  advisory reminder to regenerate or verify the owned module) exit 0.
- `--json`: emit machine-readable `pdd.update-sync.v1` JSON (`scope`,
  `prompts`, `modules`, `unowned`, `drifted`, `reminders`, `updated`, `ok`).

Path traversal (`..`), leading-`-` options/ranges, symlinks, secret-looking
paths (`.env`, credentials), malformed `pdd-bindings.json`, and binary owned or
explicit files exit 2 without writing any files.

## Autopilot on this machine

Run Autopilot commands inside a Git repository checkout (Node.js 22.20.0 or newer). Autopilot loads `WORKFLOW.md` and `.pdd/autopilot/<NAME>.md` overrides strictly from the trusted base ref (`origin/<base>`), never from an unmerged pull request or dirty working tree, falling back to the bundled playbooks in `src/autopilot/playbooks/`. See [Autopilot on your own repository](../README.md#autopilot-on-your-own-repository) for the quickstart.

<!-- BEGIN GENERATED: cli-commands:autopilot -->
| Command | What it does |
|---|---|
| `pdd autopilot start [--mode observe\|auto] [--provider NAME] [--once] [--json]` | Start Autopilot for this repository using trusted WORKFLOW.md configuration; pass --once to run a single tick immediately. |
| `pdd autopilot stop [--clear-breaker] [--json]` | Stop Autopilot for this repository; pass --clear-breaker to clear an active post-merge circuit breaker. |
| `pdd autopilot status [--json]` | Show Autopilot effective mode, runner state, circuit breaker status, and recent ledger entries for this repository. |
| `pdd autopilot tick [--issue N] [--mode observe\|auto] [--provider NAME] [--dry-run] [--json]` | Run one bounded Autopilot tick using trusted base playbooks and WORKFLOW.md; defaults to observe mode without merging. |
| `pdd autopilot cluster [--apply] [--provider NAME] [--limit N] [--json]` | Analyze open issues with the read-only BACKLOG-PLANNER playbook to group independent work, small same-file bundles, and native blocked-by links (pass --apply to write GitHub blocked-by links). |
| `pdd autopilot investigate [--provider NAME] [--json]` | Inspect post-merge CI health, circuit breaker state, and recent Autopilot ledger entries with the read-only INVESTIGATE playbook. |
| `pdd autopilot eject PLAYBOOK [--force] [--json]` | Copy a bundled Autopilot playbook (WORKFLOW.md or .pdd/autopilot/<NAME>) into this repository for local customization; pass --force to overwrite an existing file. |
| `pdd metrics [--repo OWNER/REPO] [--tz IANA] [--day-start HH:MM] [--window DUR\|today\|yesterday] [--since ISO] [--until ISO] [--markdown\|--json] [--offline]` | Measure Autopilot PR quality, merge rate, regressions, and run outcomes across one or more repositories for any custom timezone, day boundary, and duration. |
<!-- END GENERATED: cli-commands:autopilot -->

### Workflow configuration (`WORKFLOW.md`) and playbooks

Autopilot ships nine bundled playbooks under `src/autopilot/playbooks/`: `WORKFLOW.md`, `BACKLOG-PLANNER.md`, `ISSUE-CLASSIFIER.md`, `ISSUE-BEEFER.md`, `SOLVE.md`, `BREAK-IT.md`, `REVIEW.md`, `LAND.md`, and `INVESTIGATE.md`. Run `pdd autopilot eject <PLAYBOOK>` (`--force` to overwrite) to copy `WORKFLOW.md` to the repository root or another playbook to `.pdd/autopilot/<NAME>.md`, then commit and push it to your base branch so `origin/<base>` serves it.

| Key in `WORKFLOW.md` | Meaning | Default |
|---|---|---|
| `mode` | Default merge mode: `observe` (open PR and hold for human merge) or `auto` (merge or enqueue after all gates pass) | `observe` |
| `allow_same_family_in_observe` | Allow a separate clean-context read-only review from the same provider family in `observe` mode (never permitted in `auto` mode) | `false` |
| `base` | Trusted base branch name (`origin/<base>`) | `main` |
| `label` | Priority label for issue selection | `pdd:autopilot` |
| `max_concurrent` | Maximum concurrent issue runs | `2` |
| `max_turns` | Maximum turns per provider stage | `40` |
| `timeout_minutes` | Per-stage timeout ceiling in minutes | `30` |
| `max_cost_usd` | Per-stage cost cap in USD | `15` |
| `max_repair_rounds` | Maximum repair rounds after verification, break-testing, or review findings | `2` |
| `verify_command` | Optional repository test command run by the deterministic verify gate (empty auto-detects from repo config) | `""` |
| `merge_strategy` | Merge action in `auto` mode: `merge-queue` (with `expectedHeadOid` and squash/merge fallback when Merge Queue is off), `squash`, or `merge` | `merge-queue` |
| `trusted_users` | Extra explicitly trusted GitHub logins (an empty list trusts the repository owner and write-access collaborators) | `[]` |
| `protected_paths` | Extra path globs that always hold for human merge, unioned with immutable policy paths (`WORKFLOW.md`, `.pdd/autopilot/**`, `pdd.json`, `package.json`, `.github/workflows/**`, `.github/actions/**`, `CODEOWNERS`, build manifests) | immutable list |
| `hooks` | Optional worktree lifecycle hooks: `after_create` and `before_remove` | empty |
| `metrics` | Optional default window settings for `pdd metrics`: `timezone` (IANA), `day_start` (`HH:MM`), and `window` (`today`, `yesterday`, `<N>h`, `<N>d`) | empty (system timezone, `00:00`, `7d`) |
| `providers` | `default`, optional `reviewer`, and declarative CLI provider entries (`family`, `cmd`, `read_only_cmd`, `prompt_via` (`stdin` or `file` with `{prompt_file}`), optional `model`, and `account_pool`) | `agy`, `codex`, `claude`, `gemini` |

### Tick pipeline, worktrees, and trust boundaries

Each `pdd autopilot tick` runs one bounded pass under a local repository lock:

1. **Pin and select:** Resolves the repository from `origin`, checks the post-merge circuit breaker, and selects the next eligible open issue (prioritizing `label`, skipping issues with open GitHub `blocked-by` parents or bundled children claimed under a parent issue). When no issue is eligible, Autopilot checks open same-repository PRs with failing checks, conflicts, or unresolved trusted review threads and shepherds one with `LAND.md`.
2. **Sanitize and triage:** Strips untrusted comments outside `trusted_users` and repository write collaborators before assembling any prompt, redacts secrets from all outbound GitHub comments, PR bodies, workpads, and JSONL logs, and runs read-only `ISSUE-CLASSIFIER.md` (plus `ISSUE-BEEFER.md` when an issue needs a fuller specification). Passing `--dry-run` stops here with zero GitHub mutations.
3. **Claim and solve:** Claims the issue with `pdd:working`, creates an isolated Git worktree on branch `pdd/issue-<N>`, and runs `SOLVE.md` (updating owning prompts, Stories, and regression tests when the repository uses PDD).
4. **Verify, break-test, and review:** Runs deterministic kernel verification (`verify-gate`: `pdd lint --diff`, repo test / `verify_command`, and `pdd prove` when configured) on the committed `HEAD` SHA. If the diff modifies untrusted build or test scripts, Autopilot pushes a reviewable hold branch and halts (`review-before-exec-hold`) instead of executing untrusted scripts automatically. After verification passes, Autopilot runs clean-context adversarial break-testing (`BREAK-IT.md`) and blind read-only review (`REVIEW.md`) on that exact `HEAD` SHA, repairing up to `max_repair_rounds` times with multi-line failure diagnostics.
5. **Workpad and merge gate:** Opens or updates one PR, updates a single `## PDD Autopilot Workpad` comment in place on the issue, and runs the merge gate. In `observe` mode, Autopilot leaves the PR ready for human merge. In `auto` mode, Autopilot requires `mode: auto` in trusted `WORKFLOW.md`, a cross-family reviewer provider (`family` different from the builder), green checks and zero unresolved review threads on the exact `HEAD` SHA, zero `protected_paths` edits, and an inactive circuit breaker.

### Post-merge circuit breaker and local state

Autopilot monitors post-merge base-branch CI runs, reverts of Autopilot merges, and reopened closed issues (`reopenThreshold: 2` by default). When a regression trips the circuit breaker, Autopilot forces `observe` mode and refuses `--mode auto` until you run `pdd autopilot investigate`, resolve the regression, and clear the breaker with `pdd autopilot stop --clear-breaker` (or run explicitly in `observe` mode).

Local state is stored privately (`0600`/`0700`) under `$PDD_STATE_DIR/autopilot/` (default `~/.local/state/pdd/autopilot/`) in four subdirectories: `ledger/` (redacted JSONL event logs), `runner/` (start/stop state), `locks/` (per-repo tick locks), and `breaker/` (circuit-breaker state). `pdd autopilot status [--json]` reads local state and trusted `WORKFLOW.md` with zero AI calls.

## Machine and account health

When [Cloud accounts](#cloud-accounts) are enrolled or accepted on this machine,
`pdd` and `pdd autopilot` lease accounts automatically per step with zero switches
while both the 5-hour and weekly windows stay below 100%. When a login reaches 100%
on its 5-hour or weekly window (or returns `429 usage_limit_reached`), `pdd` reports
usage to PDD Cloud, selects the ready account with the soonest weekly reset, and
retries the step cleanly. When every account is cooling, Autopilot parks the stage
as an external outage without penalizing the issue until quota resets.

## Cloud accounts

`pdd accounts` manages Codex and Claude logins in PDD Cloud from one local install
of `@openai/codex` (isolated in `$PDD_STATE_DIR/codex-home`, default `~/.local/state/pdd/codex-home`, leaving `~/.codex/auth.json` untouched) and `@anthropic-ai/claude-code`
(isolated in `$PDD_STATE_DIR/claude-home`, leaving `~/.claude/settings.json` and `~/.claude.json` untouched). PDD never spends or triggers usage-reset credits.

<!-- BEGIN GENERATED: cli-commands:accounts -->
| Command | What it does |
|---|---|
| `pdd accounts [--json]` | List enrolled and shared Cloud accounts, active selection, 5-hour and weekly usage windows, refresh status, and pending invites. |
| `pdd accounts list [--json]` | List enrolled and shared Cloud accounts, active selection, 5-hour and weekly usage windows, refresh status, and pending invites. |
| `pdd accounts status [--json]` | Show Cloud account enrollment, isolated Codex home, shell auto-switch status, active leases, and token refresh/expiry health. |
| `pdd accounts add [--provider codex\|claude] [--label NAME] [--loop] [--replace] [--device-auth] [--with USER\|ORG/TEAM[,...]]` | Sign in inside an isolated folder, upload the encrypted bundle to PDD Cloud, materialize in PDD's isolated Codex home or Claude home, and optionally enroll in a loop, replace an existing label, or share immediately. |
| `pdd accounts import [--provider codex\|claude] [--from PATH] [--label NAME] [--replace] [--with USER\|ORG/TEAM[,...]]` | Import a local or external Codex auth.json or Claude token into PDD Cloud, materialize in PDD's isolated Codex home or Claude home, and optionally replace an existing label or share immediately. |
| `pdd accounts use LABEL [--provider codex\|claude]` | Pin and materialize LABEL (including cooling accounts) in PDD's isolated Codex home or Claude home. |
| `pdd accounts next [--provider codex\|claude]` | Skip the active login and switch to the next ready account sorted by soonest weekly reset. |
| `pdd accounts reset LABEL [--provider codex\|claude] [--credit-id ID] [--dry-run] [--yes] [--json]` | Inspect (--dry-run) or spend a Codex usage-limit reset credit for LABEL (works on cooling seats). |
| `pdd accounts codex [ARGS...]` | Launch an interactive Codex session with live Cloud account quota monitoring and automatic mid-session resume rotation. |
| `pdd accounts sync [--provider codex\|claude] [--quiet] [--timeout-ms MS]` | Refresh the PDD-managed login from PDD Cloud when near expiry or at 100% usage; no-op when cached and healthy; fail-open when offline. |
| `pdd accounts auto on\|off\|status` | Manage the opt-in fail-open shell wrapper in ~/.zshrc, ~/.bashrc, and ~/.config/fish/config.fish for plain terminal codex and claude launches (off by default). |
| `pdd accounts pause LABEL [--provider codex\|claude]` | Pause automatic leasing for LABEL. |
| `pdd accounts unpause LABEL [--provider codex\|claude]` | Resume automatic leasing for LABEL. |
| `pdd accounts share LABEL [--provider codex\|claude] --with USER\|ORG/TEAM[,...]` | Share LABEL with GitHub users, organization teams, or @ORG targets without exposing raw credentials. |
| `pdd accounts share --all [--provider codex\|claude] --with USER\|ORG/TEAM[,...]` | Share all owned Cloud accounts (optionally filtered by provider) with GitHub users, organization teams, or @ORG targets. |
| `pdd accounts accept INVITE` | Accept a pending Cloud account share invite. |
| `pdd accounts unshare LABEL [--provider codex\|claude] --user USER` | Revoke shared access to LABEL for USER. |
| `pdd accounts unshare [LABEL] [--all] [--provider codex\|claude] [--user USER] [--with USER\|ORG/TEAM[,...]]` | Revoke shared access for users, organization teams, or @ORG targets across LABEL or all owned accounts. |
| `pdd accounts leave LABEL [--provider codex\|claude]` | Leave a shared Cloud account. |
| `pdd accounts remove LABEL [--provider codex\|claude]` | Delete LABEL from PDD Cloud and revoke active leases. |
| `pdd accounts log LABEL [--provider codex\|claude] [--json]` | Show the lease and sharing audit log for LABEL. |
<!-- END GENERATED: cli-commands:accounts -->

Standalone gateway launchers:

| Command | What it does |
|---|---|
| `pdd-codex [CODEX_ARGS...]` | Launch your installed `codex` binary through the PDD Cloud `/backend-api` gateway using your `~/.codex` chats, skills, plugins, and `config.toml` while sharing one temporary machine runtime lease and leaving personal `~/.codex/auth.json` untouched (`--account LABEL` pins a single account; `pdd-codex logout` revokes the runtime lease only) |
| `pdd-claude [CLAUDE_ARGS...]` | Launch your installed `claude` binary through the PDD Cloud `/v1/claude-gateway` gateway using a private `0600` temporary `--settings` file while keeping your `~/.claude` chats, plugins, skills, hooks, MCP servers, Claude in Chrome, and `~/.claude/settings.json` untouched (`--account LABEL` pins a single account; `pdd-claude logout` revokes the runtime lease only) |

- **Encrypted vault, zero-plaintext gateway grants, and constant gateway URLs.** PDD
  Cloud encrypts each account's refresh credential with envelope encryption bound
  to the account record. Codex and shared Claude `gateway_grant` leases
  (`delivery_mode: "gateway_grant"`) deliver only a short-lived revocable `pddg_…`
  gateway grant routed through PDD Cloud (`openai_base_url` and `chatgpt_base_url`
  pointed at the constant `<origin>/v1/codex-gateway` base URL on Codex's native
  `openai` provider with a `[model_providers.pdd_codex_gateway]` compatibility
  alias for `pddg_lse_…` grants, `ANTHROPIC_BASE_URL` for Claude), with zero real
  OpenAI or Anthropic OAuth tokens written to disk, seamless `codex resume` /
  `codex fork` session compatibility, and automatic `codex app-server` daemon
  refresh on credential switches. Legacy `direct_stripped` Codex passes write
  `refresh_token: ""` (`0600`) inside `$PDD_STATE_DIR/codex-home` so only PDD Cloud
  refreshes single-use OAuth tokens. Local state in `$PDD_STATE_DIR/accounts-state.json`
  (`0600`) stores metadata and refresh timestamps only, with zero tokens.
- **Stick-Until-100% and automatic `reauth_required` skip.** Inside `pdd` and
  `pdd autopilot`, steps stay on the active leased account with zero switches while
  both the 5-hour and weekly windows remain below 100%. Brief burst `429` responses
  below 100% retry on the same account so the prompt cache stays warm. Revoked or
  expired credentials (`reauth_required`, `401`, `token_revoked`, `invalid_grant`)
  surface as `reauth_required` in `pdd accounts list` and `pdd accounts status`
  and are skipped automatically during rotation. At 100% on either window, `pdd`
  reports the window to PDD Cloud, cools the account until `reset_at`, and switches
  to the ready account whose weekly window resets soonest.
- **Per-step isolation.** Owner Codex steps write the leased stripped `auth.json`
  (`0600`) into a disposable `0700` temporary folder (`/tmp/pdd-cx-…`) that symlinks
  `~/.codex/{config.toml,skills,memories,sessions,rules}`. Shared Codex gateway
  steps write zero `auth.json` in `/tmp/pdd-cx-…`, symlink
  `~/.codex/{skills,memories,sessions,rules}`, merge user settings such as
  `[mcp_servers.pdd]` into `/tmp/pdd-cx-…/config.toml` (`0600`), and pass
  `PDD_CODEX_GATEWAY_GRANT` via the child environment with `shell_snapshot = false`
  and `shell_environment_policy.filters`. Concurrent plain terminal chats keep their
  own `~/.codex/` untouched, and zero tokens appear in process arguments. Claude
  steps pass `CLAUDE_CODE_OAUTH_TOKEN` in the child environment, plus
  `ANTHROPIC_BASE_URL` on shared gateway grants.
- **Isolated PDD homes and opt-in terminal auto-switch.** Local Codex leases
  live inside `$PDD_STATE_DIR/codex-home` (`~/.local/state/pdd/codex-home`, mode
  `0700`, with `cli_auth_credentials_store = "file"`, merged user `~/.codex/config.toml`
  settings, and symlinked `~/.codex` skills, memories, sessions, history, and rules),
  leaving `~/.codex/auth.json` untouched. `pdd accounts auto on` writes one marked
  block in `~/.zshrc`, `~/.bashrc`, and `~/.config/fish/config.fish` that routes
  plain `codex` and `claude` invocations through `PDD_CODEX_AUTO_FAIL_OPEN=1 command pdd-codex`
  and `PDD_CLAUDE_AUTO_FAIL_OPEN=1 command pdd-claude` (passing through to stock
  `codex` / `claude` when `pdd-codex` / `pdd-claude` is absent, or failing open to
  personal credentials on transient Cloud outage while keeping `codex login` / `logout`
  on `~/.codex`). Set `PDD_LEGACY_PTY_ROTATE=1` to use the legacy `pdd accounts sync`
  and `pdd accounts codex --` PTY rotation path. `pdd accounts auto off` removes the
  marked block cleanly.

## GitHub API budget

`pdd autopilot` and `pdd graph` use your own `gh` sign-in, so their GitHub calls use your hourly GitHub API limit (5,000 REST calls for a person). Conditional reads send the ETag of the last reply; a `304` reply means nothing changed and does not count against the limit.

For `pdd graph`, pdd keeps one saved native dependency snapshot per repository under `~/.local/state/pdd/autopilot/github/` (`H.snapshot.json`, private to you). Incremental reads ask GitHub for issues updated since the last snapshot, compare native link identities in batches (falling back to full REST link pages when a batch connection is incomplete), and rebuild the open index once a day so deleted or moved issues drop out. Safety reads (claim checks, heartbeats, trust lookups, and write readbacks) always query GitHub directly.

The dependency snapshot's temporary lock is `github/H.snapshot.json.lock` beside `github/H.snapshot.json`. If a writer exits while holding this lock, later saves refuse to overwrite the snapshot. To recover, stop local PDD operations for that repository, confirm that no snapshot writer is still running, and remove only that empty lock directory while keeping the snapshot file.

## Tests on the PDD interpreter

Before a check, PDD prints one local plan. It lists target Stories, the changed
paths that affect each Story, and their dependency closures. A full batch also
lists unrelated Stories as baseline obligations. The plan shows estimated model
calls and a maximum that includes one restart replacement per test. It does not
authorize more calls. A full check with a missing interface or undefined call
bound stops with a named prerequisite and no paid check.
This is local issue work. Repair the named interface or call bound, then run a
fresh `pdd test`. A saved read or `pdd test --retry BATCH` returns the local
result and repair guidance with exit 4. It keeps the batch history and sends no
paid work. An interpreter wait cannot repair a local prerequisite.

Check JSON and saved batches include `check_plan`. Results also include
`check_scope`, with separate target and baseline states and recovery guidance.
A baseline failure stays in the failed full batch. Hand it to its owner; do not
rerun unchanged target checks to repair it. The classification does not prove
the failure's age or owner. Required repository full-pass gates still apply.
Saved reads use the original plan. Without reliable change scope, PDD marks the
selection as conservative and retains the selected Stories as targets.
Deleted generated implementations keep their owner through the comparison
revision's Generated-from header. If permitted metadata cannot prove a deleted
path's owner, the selected Stories remain conservative targets. Workspace
exclusions also apply to these historical metadata reads.

`pdd lint`, `pdd test` and `pdd test --files` report broken selected tests first,
with the file, reason and fix step. Missing or unreadable dependencies and invalid
test files do not stop other selected tests. The summary counts tests that could
not run. JSON and saved batches retain these rows. The command exits nonzero if
any selected test is broken. Broken tests are not sent for paid checks.
Local numeric-review metadata keeps the same isolation. An unreadable test
retains its refusal while valid reviews still apply to readable siblings.
This also applies when a selected test changes during source capture. Capture
checks its criterion texts and coverage against the captured Story before upload
or cached-pass reuse. Authored partial-test metadata still refuses the test.
A test with no exact criterion is refused and keeps all not-checked reasons.

A Story criterion with no check or no exact check is reported as
`not checked: <reason>`. Other criteria still run. An omitted Story item is also
not checked. The Story is not a full pass while any criterion is not checked,
and it cannot enter the complete-pass cache. PDD uses the engine's exemption
format in the uploaded scenario copy. It leaves authored files unchanged.
Changed criterion text and other malformed test rules still refuse the test.

<!-- BEGIN GENERATED: cli-commands:interpreter -->
| Command | What it does |
|---|---|
| `pdd test --target code [PATH\|STORY...] [--ports real] [--json]` | Run Story or individual scenario JSON (tests/<file>.json) cases against declared CLI, HTTP, or MCP code targets without AI calls (--ports real runs result and error checks against real databases or services while reporting unbridged world and calls checks honestly as not run). |
| `pdd test --target both [STORY...] [--ports real] [--fresh] [--max-calls N] [--timeout MIN] [--json]` | Run the same Story cases on declared code, then on the interpreter (with --no-jit enforced), and report every step and criterion where the two disagree. The interpreter run reuses unchanged passing Stories like pdd test unless --fresh. |
| `pdd test --blind-build [STORY...] [--builds 1\|2] [--agent NAME] [--timeout MIN] [--json]` | Build CLI or HTTP code from the prompts alone with fresh agents that never see the cases or the code, run the Story cases on it, and with 2 builds compare both builds on every case, decision and probe input. |
| `pdd test --blind-build --resume ID [--timeout MIN] [--json]` | Continue the unfinished agents of a blind build run from their checkpoints, then check and compare again. |
| `pdd test --affected [--cache-clear] [--json] [--details] [--timeout MIN] [--max-calls N]` | Check every affected Story with conservative full fallback and a separate historical baseline report; required full-pass gates still apply. Also accepts --fresh and --batch-timeout MIN. |
| `pdd test --affected --files [--app-map PATH] [--json]` | Dry-run affected Story selection and list the exact upload files and byte sizes for affected Stories; 0 AI calls, 0 network calls. |
| `pdd test --journeys [JOURNEY] [--max-calls N]` | Check all root product journeys or one journey. Also accepts --fresh and --batch-timeout MIN. |
| `pdd test [PATH\|STORY...] [--lf] [--cache-clear] [--fresh] [--json] [--details] [--timeout MIN] [--batch-timeout MIN] [--max-calls N]` | Check stories or individual scenario JSON files (tests/<file>.json) on the PDD interpreter with your gh login: automatically reconciles stale prior reservations when present (fail-open with bounded timeout), reuses unchanged passing Stories from .pdd/cache/test/; --lf selects previous failures in scope or uses the normal selection when none match, --cache-clear clears the cache and sends the selected Stories again (the interpreter may reuse saved answers), --fresh bypasses local cache reuse and server-side saved answers (fresh: true; also accepted with --affected and --journeys); sends selected PATH or STORY dependencies (every Story when you name none), waits for every check (no default limit in any shell; --timeout MIN caps each Story wait and --batch-timeout MIN caps the whole batch wait) with a progress line every 30 s, then prints one table with report links. Defaults to 12 calls per step, at least 18 and at most 1000; --max-calls accepts 1 to 1000. |
| `pdd test [PATH\|STORY...] --live-local --command-manifest PATH [--allow-live-writes] [--json] [--details] [--timeout MIN] [--max-calls N]` | Check Stories against allow-listed local commands defined in PATH on your machine (read-only by default; --allow-live-writes enables manifest write commands with a fresh terminal yes confirmation per write). Keep the manifest excluded from uploaded Git source. |
| `pdd test [PATH\|STORY...] [--max-total-calls N] [--no-restart-replacement] [--max-calls N] [--timeout MIN] [--json]` | Cap logical interpreter calls across all selected Stories and any permitted service-restarted replacement (--max-total-calls 1..999999), or decline automatic service-restarted replacement (--no-restart-replacement; saved across --read and --retry). Also accepted with --affected, --journeys and --batch-timeout MIN. |
| `pdd test --read [BATCH\|CALL_ID] [--json] [--details] [--timeout MIN]` | Read saved results (--details includes step and check detail, outputs, errors, calls and draft interfaces; also accepts --batch-timeout MIN); a normal Check held for lint may continue its original checks. Other reads send no work. |
| `pdd test --retry BATCH [--json] [--details] [--timeout MIN]` | Retry only confirmed unstarted checks from a saved batch, with the same source and call caps (also accepts --batch-timeout MIN); preserve completed and uncertain runs. |
| `pdd test --retry-unresolved BATCH [--json] [--details] [--timeout MIN] [--batch-timeout MIN] [--max-calls N] [--max-total-calls N] [--fresh]` | Reconcile expired reservations for a saved batch, skip already-passed scenarios, and re-run all non-passed scenarios (partial, unknown, not_run, and failed) in a new check batch. |
| `pdd test --reconcile REQUEST_ID\|BATCH [--json]` | Read-only reconciliation of a historical CHECK request UUID against the PDD interpreter, or reconcile unresolved prior reservations for a saved local batch ID without replaying checks. |
| `pdd test --reconcile-stale [--json]` | Reconcile unresolved stale prior batch reservations for this repository, settling confirmed receipts or expiring reservations past TTL without replaying checks. |
| `pdd test --explain-bindings [STORY...] [--json]` | Explain local resource edges, fixture selection and repairs before any paid call. |
| `pdd test --files [PATH\|STORY...] [--app-map PATH] [--json]` | List the exact selected upload files and byte sizes for Stories or individual scenario JSON files (tests/<file>.json); no network. --app-map selects the Prompt Interpreter's app map. |
| `pdd test --screen URL --drawing PATH [--look] [--json]` | Compare a real page with its drawing at the drawing viewport in installed headless Chrome/Chromium (--look also checks main colors, painted boxes and spacing within tolerance); no AI or interpreter calls. |
| `pdd lint [STORY...] [--diff [BASE]] [--json]` | Run fast offline structural, SVG layout, and optional diff checks (0 AI, 0 network). |
| `pdd lint --ai [STORY...] [--diff [BASE]] [--provider codex\|claude\|gemini] [--json] [--timeout MIN]` | Run advisory read-only AI prompt and Story lint with adaptive checklists, verified file:line quotes, and a fresh second-eyes verifier (exit 0 on AI warnings). |
| `pdd lint --local [STORY...] [--json]` | Run offline local structural, compact scenario JSON, criterion-binding, and native-evidence checks (0 AI, 0 network). |
| `pdd lint --remote [STORY...] [--json] [--timeout MIN] [--max-calls N]` | Run hosted PDD interpreter cross-prompt lint (0 AI calls) on selected Stories and dependencies; --max-calls (1..1000) previews call budgets. |
| `pdd lint --codex [STORY...] [--issue N\|FILE] [--json] [--timeout MIN]` | Run local deterministic lint plus read-only Codex readability, Story-vs-Prompt alignment, and optional issue-coverage checks. |
| `pdd lint --emit-v1 [STORY...] [--write] [--json]` | Expand compact scenario JSON files to full scenario JSON offline (--write updates each selected test file on disk). |
| `pdd lint --bind-criteria [STORY...] [--json]` | Bind matching Story acceptance criteria in selected test files to current content-hash IDs on disk; 0 AI/network calls. |
| `pdd prove [--base REF] [--focused] [--timeout MIN] [--json]` | Run offline lint, diff checks, matched verify.paths recipes, formal checks, and repository tests against REF with progress-aware streaming watch (--focused skips repo-wide verify.test when verify.paths covers every changed surface; pass --timeout MIN for a hard per-step limit). Exits 0 Proved, 1 Failed, 2 Usage, 3 Not proved. |
| `pdd prove --base REF --test CMD --expect TEXT [--overlay GLOB] [--setup CMD] [--timeout MIN] [--json]` | Run isolated base-vs-head bug-contrast proof in temporary worktrees: proves CMD fails on base with TEXT and passes on head (progress-aware watch by default or --timeout MIN; --overlay adds extra files alongside changed tests). Exits 0 Proved, 1 Failed, 2 Usage, 3 Not proved. |
| `pdd [OPTIONS] <PROMPT.md\|app-map.json> [ARGS...]` | Run a prompt program directly on the PDD interpreter (Python-style: options before the file belong to pdd; trailing args pass verbatim to CLI or typed prompts, or use -- to force passthrough). Prefix options include --fresh, --new, --data FILE, --show-data, -q/--quiet, --page, --cli, --shell, --serve [PORT], --allow-origins CSV, --trust-proxy, --serve-token TOKEN, --serve-header NAME, --max-calls N, --tab, --app-map PATH, --no-open, --no-wait, --agent NAME, and --stop. |
| `pdd <PROMPT.md\|STORY\|.> [--max-calls N] [--tab call\|screen\|terminal\|world] [--app-map PATH] [--new] [--fresh] [--no-open] [--no-wait] [--agent NAME]` | Open the prompt, Story, or whole project (.) automatically on the Prompt Interpreter: a command-line program opens a shell, HTTP routes start on localhost with an example request, screens (including single-file plain-prose UI prompts without app-map.json or Runtime interface) open the Prompt Interpreter Screen page, and typed operations open its Form tab. Make a session on the PDD interpreter with your gh login; it ends in 24 hours. A new session defaults to 400 calls; --max-calls accepts 1 to 1000. --fresh requests fresh uncached interpreter execution (fresh: true; also accepted with --page, --cli and --serve). With terminal stdout or explicit --agent, it stays running to connect your own agent; otherwise it reads saved cases once and returns. --agent selects a configured name or a default Codex, Claude or Gemini; --no-wait skips the bridge. In a terminal it adds each saved test case to the Story's test file. |
| `pdd <STORY\|.> --live-local --command-manifest PATH [--allow-live-writes] [--new] [--max-calls N] [--tab call\|screen\|terminal\|world] [--no-open]` | Run a Story or project session on the Prompt Interpreter against allow-listed local commands defined in PATH on your machine (stays in the foreground; read-only by default; --allow-live-writes enables manifest write commands with fresh terminal yes confirmation). |
| `pdd <PROMPT.md\|STORY\|.> --page [--new] [--fresh]` | Open the Prompt Interpreter browser page explicitly. |
| `pdd <PROMPT.md\|STORY\|.> --cli [--shell] [--max-calls N] [--new] [--fresh]` | Run your program in your terminal through a Prompt Interpreter session; prints a PATH line, or opens a shell with --shell. Use --shell alone to open the shell. |
| `pdd <PROMPT.md\|STORY\|.> --serve [PORT] [--allow-origins CSV] [--trust-proxy] [--serve-token TOKEN] [--serve-header NAME] [--max-calls N] [--new] [--fresh]` | Serve real HTTP requests through your Prompt Interpreter session on 127.0.0.1 (default port 8080). Opt-in --allow-origins CSV permits listed cross-origin clients (with CORS), --trust-proxy accepts forwarded Host headers from a local tunnel while binding 127.0.0.1, and --serve-token (with optional --serve-header) gates requests behind a bearer or header token. |
| `pdd --product [--parts PARTS] [--journey JOURNEY] [--max-calls N] [--no-open] [--no-wait]` | Compose declared product maps, data and planned operations into one Prompt Interpreter session. |
| `pdd --save-last [STORY]` | Save the last terminal command and its output in the original Story test file. |
| `pdd --stop [STORY\|PROMPT.md]` | Stop the open Prompt Interpreter link of a Story, prompt, or exact Try ID. |
<!-- END GENERATED: cli-commands:interpreter -->

For `--target code`, root `pdd.json` binds entry prompts under `code.targets` (or
alias `code.entries`) using typed bindings with `kind: "cli" | "http" | "mcp" | "door"`,
plus the shorthand CLI alias `code.commands` (`{"code": {"commands": {"prompts/tip.prompt.md": "node bin/tip.mjs"}}}`)
for plain-Markdown prompts. A prompt with an embedded Runtime interface can declare
`"implementation": {"kind": "cli", "command": "node bin/tip.mjs"}` on each tested
entry, and `code.commands` does not override an embedded Runtime interface. Commands
run directly with `shell: false`; shell metacharacters, NUL bytes, and newlines are
rejected. CLI targets supply string `argv` and optional UTF-8 `stdin`; HTTP targets
either start a managed server with `PORT` / `{port}` plus a `ready` probe (stopped
cleanly when done) or call a pre-running `url`; MCP targets speak JSON-RPC 2.0
(`initialize` and `tools/call`) over stdio. All 16 check operators, `json_path`,
`$step_result` references, and exact `BigInt` values are graded locally. With
`--ports real`, `result`, `error`, and `input` checks run directly against real
databases or services while unbridged `world` and `calls` checks report `not run`
honestly without faking a pass. Without `--ports real`, stateful world or port
simulation steps stay `not run`. Results are saved in `.pdd/code-test/latest.json`
with the commit and worktree dirty state; a failed or unrun Story makes the command
nonzero.

`--target both` runs the code target first in memory (preserving exact `BigInt`
values); a selection error stops before any interpreter call. It then runs the same
Stories on the interpreter with `--no-jit` enforced (unchanged passing Stories are
reused unless `--fresh`), refuses any local JIT or non-interpreter row, and matches
each check by scenario file, step, criterion, target (`result`, `world`, `calls`,
`error`, or `input`), and path while preserving real measured actual values across
all check operators. A check is `disagree` when one side passed and the other failed,
or both failed with different values. The report lists each disagreement with the
expected value and both actual values.

Ordinary `pdd test` reuses complete unchanged Story passes from the Git-ignored `.pdd/cache/test/` folder, showing their previous pass time and zero current AI calls. `pdd test --lf` selects the last known failures; a later attempt without a verdict keeps a failure selected until it passes. With no failures in the selected scope it uses the normal selection, including unchanged-pass reuse. Completed saved reads populate the cache after source verification, dated from the original batch start, never the later read time. `pdd test --cache-clear` discards prior local evidence and runs the normal selected scope; it takes precedence over `--lf`. It sends again and prints one stderr notice with the selected Story count; the interpreter may return a saved answer for the same key.

Reuse includes reached call targets, exact authored bytes, interpreter origin, call budget, pdd version, and the interpreter build and requested model reported by job answers. A missing identity or a pass older than seven days runs again. A different build or model observed during a run also runs the selected Stories initially skipped, with a reason; after a timeout or interrupt those rows are marked not sent. Reuse requires one clean record naming the same known build and model as the pass. A clean normal run starts after the previous sample, sees no record change during the run, and has only agreeing complete identities. Overlap, any read that writes the record (even after resending), an old or unknown writer, partial or mixed observations, or multiple stored values leaves doubt and runs. A later clean normal run can restore reuse. Before sending checks, a run saves an in-progress mark with its pid and start time. Another run's mark, live or dead, makes checks run. Live marks remain until their owners finish; dead marks are retired after forcing a run. A run can finish clean only while it still owns its mark and no other run has changed the record; it removes only its own mark. A failed sign-in removes its own mark but leaves doubt. All check sends share one ownership boundary: normal checks, saved-read continuations, retries and recovery hold their own mark from before the first send until their last send and observations finish. A retry retains ownership across its initial read. Reads and retries finish with doubt; direct callers with reuse disabled still coordinate their sends. Cache clear preserves every in-progress mark. A crash therefore costs one extra run, and overlap remains doubt until a later clean run. An all-skipped local run cannot discover an interpreter update without calls. Stories using the real clock or AI-played fakes run every time and say why; completely deterministic simulation bindings and fixed clock data permit reuse. Fixed clock values must be finite numbers or ISO 8601 date-time strings; labels such as `real 2026`, `now 1` and `1` run with the real-clock reason. Unknown resource kinds or actions run. Missing Story footprints, missing sources or malformed declarations report `runs again: resource declarations unavailable`; reuse can resume once evidence is complete; plain dependencies without an interface declare no resources. An expired pass reports `runs again: saved pass is older than seven days`. `CI` unset or set to the empty string, `0` or `false` permits ordinary reuse; every other value runs every selected Story. Tracked cache files and caches copied without their external machine-local state are never reused. Damaged regular metadata heals after a completed run; its warning names `pdd test --cache-clear`. Dead-owner cache locks recover with one warning. Symlinked ancestors of `PDD_STATE_DIR` are accepted, but a final state-folder symlink is refused.

Run local source preflight and the prompt check in one shell call:

```sh
pdd test --files STORY && pdd test STORY
```

Replace STORY with the selected Story name; omit STORY to preview and check all
Stories. Each command must succeed before the next starts. Run offline `pdd lint`
first to catch local structural, SVG, and scenario problems immediately (0 AI, 0 network).
`pdd test` performs hosted interpreter lint automatically before sending checks, so
you do not need `pdd lint --remote` immediately before `pdd test`; use `pdd lint --remote`
when you want hosted cross-prompt admission diagnostics without running AI checks.

`pdd test` reuses a passing remote lint received within ten minutes for the exact same
captured source, test selection, interpreter endpoint, signed-in account,
package version and lint options. It retains the original receipt for saved
reads; reuse does not extend its age. Local validation and server admission
still run. Missing, incomplete, failed, expired or changed evidence runs lint
again. A reported current interpreter build must match the saved build; when
capacity does not report a build, reuse cannot detect a deployment inside that
short window. This receipt is independent of the complete Story pass cache and
never proves behavior or grants approval. Explicit `pdd lint --remote` always runs fresh.

`pdd lint --remote --json` includes `report_url` with the interpreter's same-origin report
link, or null when no safe link is available. Text output prints `Report: <url>`
for the same link. Saved remote lint reads retain it. Plain `pdd lint --json` runs
locally offline (`pdd.local-lint.v1`) with zero network calls and no report URL.

- A new Prompt Interpreter session defaults to 400 calls. Both `pdd test --max-calls N` and direct `pdd <PROMPT.md|STORY|.> --max-calls N` accept 1 through 1000. Checks default to 12 calls per step, at least 18 and at most 1000. Choose at least three times your worst-case estimate.
- `pdd test` and saved-batch `pdd test --read BATCH` wait until every Story ends in every shell. Only `--timeout MIN` (per-Story wait) and `--batch-timeout MIN` (whole-batch wait) set caller limits. Use the shell tool's longest timeout or an exit-notifying background task; if stopped, run the printed recovery read once. Never poll every minute.
- The optional profile job cap has no default limit. Set `PDD_MAX_JOBS` to a positive safe decimal integer to share that cap across repositories and worktrees among local pdd processes that set it; capped jobs wait their turn and show how many jobs are ahead. An invalid value warns once per command and uses no cap. When the interpreter is busy and confirms that your job did not start, pdd waits and tries again until your wait ends. After a saved lint passes, `--read` can start the original checks that were waiting for it, using the same files, owner and call limits. `--retry BATCH` retries checks confirmed never started, using the same files after lint passes. See [waiting for capacity](lint-capacity.md) for recovery and restart handling.
- Check source uploads use at most 8 unanswered POSTs at once per pdd process. Set `PDD_MAX_UPLOADS` to a positive safe decimal integer (leading zeros are allowed); invalid values warn once and use 8. Each answered POST or transport failure frees its place while server jobs continue running; GET reads use no upload places. This laptop upload setting protects your own connection from the 90-second POST timeout, and is not a server limit. It uses no shared job-slot queue.
- Lint and check results use `waiting`, `sent`, `passed`, `failed`, `refused`, `partial` or `not run`. Every result except `passed` includes a reason code in text, JSON, saved batches and PR evidence. Only `passed` is a full pass.
- Default `pdd lint` runs fast offline structural, SVG, scenario, and optional `--diff` checks with 0 AI calls, 0 network calls, and 0 batch-state writes. `pdd lint --local` runs the offline local assessment path (including local scenario/criterion checks) and reports `partial` with code `local-only` when run through runtime assessment; it cannot substitute for hosted `pdd test`. Use `pdd lint --remote` for hosted interpreter cross-prompt lint (0 AI calls).
- For a new check, `--timeout MIN` starts after the free lint. Preliminary lint has a separate wait of MIN minutes, capped at 90 seconds in an agent shell. This bound includes maintenance, local slots and capacity waits. A timeout reports `timeout-flag` and names `--timeout`. Standalone `pdd lint --remote --timeout MIN` bounds remote lint itself, including admission and capacity waits before sending. A caller stop cause takes precedence over `server-busy`; raw capacity receipts keep their server codes. A default remote lint wait reports `deadline`.
- Offline-only work uses `pdd lint --local`, local authoring review, `pdd files` and `pdd test --files`. It is not a server lint pass. Factories can bind through opaque handles and collections (or explicit interface v2 instances); ports and SQL, blob and compute resources cover declared simulation. Native effects stay unbound; see [Interpreter boundaries](runtime-boundaries.md).
- Running `pdd STORY` for a paused Prompt Interpreter session explicitly reopens the same session before showing its link. Its original expiry and remaining call allowance stay in force; an unconfirmed reopen is nonzero.
- A `draft` prompt can be checked, and its result is marked DRAFT. A DRAFT pass is not an approval.
- With no test file, `pdd test` says `No tests found` and lists why, for example a Story with no `tests/<story>.json`, a `.json` file in a test folder that matches no Story, or a prompt that ends in `.prompt` instead of `.prompt.md`.
- A GitHub login that is not invited gets one line: `Your GitHub login NAME is not on the PDD interpreter invite list yet. Ask the PDD team to add you.` A GitHub account without PDD Cloud access gets the server's sign-up line (sign up at https://promptdriven.ai/login). When PDD Cloud cannot check the account, pdd says at once `PDD Cloud could not confirm your access. Try again in a minute.` A pdd that is too old gets `Please update pdd: …`. All of these exit with code 5.
- The interpreter address is set in one place in pdd. You do not need to set it.

Linked `.ui.svg` drawings specify the screen's parts, words, spatial order, ids and named state. Offline structural `pdd lint` validates `.ui.svg` XML and `viewBox` sanity, HTML screen app-map `"stylesheets"`, whole-event `{"$ref": "/event"}` app-map bindings, compact scenario compilation, and built-in deterministic rules (`broken-prompt-header`, exact-case `broken-dependency-link` and `broken-relative-link`, `truncated-markdown-fence`, `truncated-markdown-table`, `prompt-malformed-operations-cell`, `story-missing-criteria`, `story-unbound-criteria`, `scenario-oversized`, `inverted-native-only-dependency`, `prompt-dependency-cycle`, `duplicate-owner`, `misplaced-test-prompt`, `prompt-missing-title`, `prompt-missing-dependencies`, and `--diff` structural checks `diff-focus-only`, `diff-conflict-marker`, and `diff-shadow-bin`); semantic prose, clarity, and cross-file port-parity review runs through `pdd lint --ai`. Projects can configure `"lint"` in root `pdd.json` with `"disable"`, `"rules"` (`"off" | "warn" | "error"`), `"scenario"` (`{"max_steps": 15, "max_world_bytes": 16384}` for the non-blocking `scenario-oversized` rule), and base-trusted `"commands"` on top of the built-in defaults; default warnings do not change the exit code, while `"error"`-severity rules fail lint with exit code 1. Default local lint also checks any explicit schemas and frontmatter declarations in workspace prompts; malformed declarations exit 4. Named Runtime Story local lint stays advisory; dependency prompts supply layout and ownership context. A native-only declaration needs a reason. These local checks do not certify semantic or visual agreement. `--local` belongs to `pdd lint`; it mixes only with Story names and `--json`. `--codex` belongs to `pdd lint`; it mixes only with Story or prompt paths, `--issue N|FILE`, `--json` and `--timeout MIN` (`--issue` requires `--codex`).

An explicitly selected Story with a `Native validation` owner link is assessed from its saved native evidence by `pdd lint STORY`, including `pdd lint --local STORY`. This reads no hosted service and creates no association. Missing native proof exits 1; complete current whole-Story proof exits 0. It is separate from the SVG-only advisory for Runtime Stories.

For a built screen, serve the app in the state shown by its drawing and run, for example, `pdd test --screen http://127.0.0.1:8080/ --drawing prompts/views/active__stacked.ui.svg` (add `--look` to check main colors, painted boxes, box bounds and spacing within tolerance without pixel equality). Set `PDD_CHROME_PATH` to a Chrome/Chromium executable when discovery needs help. The command checks every visible text occurrence and id, including numeric values, at the SVG viewport; metadata, hidden and context-only drawing regions are excluded. It accepts center differences of at most 15% per viewport axis and requires the same spatial order of separated parts; `--look` appends `look` rows for the canvas color and painted card/section/control boxes so an unstyled screen fails. It prints a `Screen vs drawing` table for the code PR; retain any stricter accepted visual comparator. Exit codes are 0 for pass, 1 for mismatch, 2 for invalid input and 5 when browser/navigation execution fails. `--screen` requires `--drawing`, accepts only `--look` and `--json` alongside them and takes no Story names. JSON includes the comparison rows and `exit_code`.

For a supported Prompt Interpreter Screen viewer, comparison waits up to 10 seconds after
page load for readiness, app fonts and layout. It inspects only the marked
same-origin app iframe or open shadow surface, using the app's local viewport.
Shell labels and offsets do not participate. Comparison never opens the app,
clicks controls or sends an action. If the app is not open, deliberately open it
before rerunning; opening can spend AI calls.

Exit 6 means the Screen is not ready, rather than a drawing mismatch. Text gives
the state, reason and next step without a parts table. JSON contains exactly
`drawing`, `url`, `outcome` (`not-ready`), `code` (`screen-not-ready`), `state`,
`reason`, `message` and `exit_code` (6), without `rows` or `passed`. Reasons include
`timeout`, `not-open`, `state-read-failed`, `render-failed`, `action-unknown`,
`surface-unavailable` and `viewer-update-required`. An old or unsupported viewer
must be updated before comparison. An unknown action needs read-only state
reconciliation; the comparator never sends it again. Ordinary page reports and
exit codes remain as described above.

See [Check prompts on the PDD interpreter](USAGE.md#7-check-prompts-on-the-pdd-interpreter) for the exit codes, `pdd test --help`, `pdd lint --help` and `pdd . --help` for the options, and [`skills/pdd/references/stories.md`](../skills/pdd/references/stories.md) for the file formats.

The Prompt Interpreter's agent fills the fields directly when supported. It runs the action only when you explicitly ask, in your own words; otherwise you press Run. Actions use the session call budget. Older pages keep manual Fill fields and Run.

## Try tools for your agent

<!-- BEGIN GENERATED: cli-commands:mcp -->
| Command | What it does |
|---|---|
| `pdd mcp` | Serve the current repository’s Try tools over stdio MCP. |
<!-- END GENERATED: cli-commands:mcp -->

The tools are `try_open`, `try_state`, `try_run`, `try_observe`, `try_check` and `try_save_case`. `try_open` and `try_state` include `source_sha256`, `engine_sha` and `server_commit` for the open Try. Supply `try_id` to bind an existing running session without opening or reopening one, and use `try_observe` to read call and session state without replaying a run. Use them when the person asks to try behavior. Runs count against the session call budget and appear in the Prompt Interpreter. Saved results are separate recorded cases with exact starting data. Complete missing Story coverage before `pdd test`; observations need review and are never approved expected values. MCP protocol messages use stdout; progress and diagnostics use stderr.

## Other commands

<!-- BEGIN GENERATED: cli-commands:other -->
| Command | What it does |
|---|---|
| `pdd vector export [INPUT] [--out PATH] [--story PATH] [--entry PATH] [--op OP] [--criterion ID] [--max-steps N] [--split] [--write] [--json]` | Convert formal test specs (pdd.formal-vectors.v1) or Quint ITF traces into pdd lint-clean Short JSON companion vectors offline (dry-run by default; pass --write with --out PATH to write files). |
| `pdd jobs` | List active and waiting interpreter jobs on this machine without contacting the interpreter. |
| `pdd completion bash\|zsh` | Print local shell completion. |
| `pdd` | Show local commands. |
| `pdd --help` | Show local commands. |
| `pdd -h` | Show local commands. |
| `pdd help` | Show local commands. |
| `pdd help prompting` | Show how to write prompts, Stories and tests, and where the guide is. |
| `pdd --version` | Show this package version. |
| `pdd -V` | Show this package version. |
| `pdd -VV` | Show this package version and the interpreter build and supported formats; unknown when unavailable. Uses existing gh sign-in, with no AI call. |
<!-- END GENERATED: cli-commands:other -->

`pdd -VV` skips PATH and skill diagnostics. It reads the existing token with a
two-second limit, then sends at most one `GET /v1/version` to the configured
interpreter origin. The request and response body have one ten-second limit.
It follows no redirects, sends no source, starts no jobs and makes no AI calls.
When the interpreter also reports `service_sha`, `pdd -VV` prints `PDD service: <sha|unknown>` right after `PDD interpreter:`.
Format IDs keep the interpreter's order; an empty list shows `none`, and a
missing or unsafe list shows `unknown`. Each version flag must be one exact
token; repeated flags, extra operands and `--verbose` are unsupported.

## Formal-to-vector export

`pdd vector export [INPUT] [--out PATH] [--story PATH] [--entry PATH] [--op OP] [--criterion ID] [--max-steps N] [--split] [--write] [--json]`
converts formal boundary matrices, shrunk property-test counterexamples (`pdd.formal-vectors.v1`), or Quint/Apalache Informal Trace Format (ITF) JSON traces (`#meta` + `states`, unwrapping `#bigint`, `#tup`, `#set`, and `#map`) into `pdd lint`-clean Short JSON companion vectors (`tests/<Story>.<focus>.json`) offline with zero AI or network calls.

- **Dry-run by default:** Without `--write`, `pdd vector export` prints the generated Short JSON preview (or structured `pdd.formal-vectors-export.v1` JSON with `--json`) to stdout and writes zero files. Omit `INPUT` (or pass `-- -`) to stream JSON on stdin directly from Python (`pytest`/Hypothesis), Go, Rust, or Quint.
- **Chunking & hygiene guarantee:** Every exported document is verified through the Short scenario compiler (refusing missing checks, malformed JSON Pointers, or `patch` keys set to `null`) and preserves exact integers outside IEEE-754 safe precision. When input cases exceed `--max-steps` (default `15`), `pdd vector export` refuses with `max-steps-exceeded` unless `--split` is supplied to emit numbered companion files (`tests/<Story>.<focus>-01.json`, `tests/<Story>.<focus>-02.json`, ...).
- **Safe writes:** `--write` requires a repository-local regular `--out PATH` and refuses path traversal or symlinked targets.

## Run from a source checkout

From a clone of this repository, run the CLI without a global install:

```sh
npm ci --ignore-scripts
node bin/pdd.mjs --help
node bin/pdd.mjs --version
npm test
```

You need Node.js 22.16.0 or newer (22.20.0+ for Autopilot). Install dependencies with `npm ci --ignore-scripts` (the only runtime dependency is `@promptdriven/runtime-client`); there is no build step. See [CONTRIBUTING.md](../CONTRIBUTING.md).

Check, remote lint and Prompt Interpreter session setup use [local bookkeeping and capacity waiting](lint-capacity.md); they share a local slot cap when `PDD_MAX_JOBS` is set. Local waiting, maintenance and interpreter queue time all use the existing caller wait. Direct `pdd <PROMPT.md|STORY|.>` execution uses one five-minute setup allowance for lint and the rest of setup in every shell; it adds no timeout flag.

A saved Prompt Interpreter setup is read by its original request ID before any new setup is considered. A plain repeat keeps that ID when the setup is pending, unknown, missing, expired or ended; it does not create a replacement. Recovery diagnostics name the original UUID and its authenticated `GET /v1/runs/<UUID>` status endpoint. A known running setup reuses its existing link. Start a separate setup deliberately with `--new` after reconciling the original outcome. An unknown setup result does not prove zero AI calls or zero external effects.

`pdd <PROMPT.md|STORY|.> --cli [--shell] [--max-calls N] [--new] [--fresh]`

Use the program in your own terminal. Copy the printed PATH line or run the absolute shim path (`--fresh` bypasses saved answer caches).

`pdd <PROMPT.md|STORY|.> --serve [PORT] [--allow-origins CSV] [--trust-proxy] [--serve-token TOKEN] [--serve-header NAME] [--max-calls N] [--new] [--fresh]`

Serve the prompt, Story, or whole project on `127.0.0.1` (default 8080; `--fresh` bypasses saved answer caches; opt-in `--allow-origins`, `--trust-proxy`, and `--serve-token` with optional `--serve-header` permit cross-origin, tunneled, or token-gated requests).

`pdd --save-last [STORY]`

Append the last command and its observed output to its original Story test file.

An explicit `pdd lint --remote` that is still queued/running exits 3 and prints its saved read command; exit 0 means validation finished successfully. The all-Story cost estimate includes entry executions, declared saved-data operations and nested prompt-call allowances. Conditional operations may use fewer calls; `--max-calls` remains the hard cap.

Virtual CLI and HTTP startup print `Try AI usage` on stderr. Each virtual CLI command appends its usage line to stderr, keeping program stdout and exit status intact. It distinguishes calls for this command, total used and remaining in this session, and the session cap. Unknown counters stay unknown. Named HTTP routes carry `x-pdd-ai-calls`, `x-pdd-try-used`, `x-pdd-try-remaining`, `x-pdd-try-cap`, and `x-pdd-usage-source` headers; response bodies and program statuses stay intact. `runtime` identifies a confirmed call receipt; `last-known` identifies cached session allowance on a local zero-call response such as an unmatched route. Session allowance is separate from an account or tester allowance. Usage reads spend no model calls and never repeat commands.

`pdd test --read CALL_ID` reads an authenticated owner call receipt by UUID without sending the operation again. Interrupted `pdd <PROMPT.md|STORY|.> --cli` commands print the recovery command for this read. See [module binding coverage](runtime-bindings.md) for selected Story coverage and unbound reasons.

`pdd prove --base REF --test CMD --expect TEXT` leaves the repository checkout unchanged and runs both base and head snapshots in isolated temporary worktrees (using a progress-aware watch by default, or a hard per-phase limit when `--timeout MIN` is passed; timed-out or stuck runs report `Not proved`). `--overlay GLOB` adds extra matching files alongside the changed test files overlaid onto the base worktree. `--expect TEXT` matches in the failing base run's combined output (prefer a concrete assertion message rather than a test title). When `--setup` is omitted and manifests or lockfiles are unchanged, temporary worktrees reuse existing local dependency directories (`node_modules`, `.venv`, `venv`) via temporary symlinks; include `--setup` when fresh installation is required. Temporary worktrees and symlinks are removed cleanly when execution finishes. Reference `verify.paths` verification scripts by repository-relative path (for example `node scripts/verify.mjs`) so protected-path checks protect them automatically; if `pdd.json` sets `verify.report`, add that generated report path to `.gitignore` so repeated `pdd prove` runs keep a clean `commit` proof scope.

Preliminary lint shares Check's unlimited default caller wait; standalone remote lint retains its 90-second agent default and unlimited interactive wait. `--timeout` bounds either, with no separate lint cap. A saved-batch read of a lint-held Check waits without a default limit, retains the saved interpreter origin and dispatches each original check at most once. Explicit retry retains its finite default wait. Standalone lint reads never send checks.

Before sending work, pdd asks whether the interpreter has room. During announced maintenance, it shows the end time and reason, then waits within the same deadline. If the interpreter does not offer this information, pdd uses the reply to the submission instead. A queued job keeps its ID while pdd shows its place. If the interpreter confirms that a check ended because the service restarted, pdd tries that check once more and saves both attempts and their usage. If a reply is lost or the outcome is uncertain for another reason, pdd reads the original job without sending it again.

## Shared records

<!-- BEGIN GENERATED: cli-commands:contracts -->
| Command | What it does |
|---|---|
| `pdd contracts` | List shared records, their users and Stories stale since their last check; local working files only. |
| `pdd contracts sync [--write]` | Show proposed changes for moving schema copies to references; apply only with --write. No interpreter calls. |
| `pdd product contracts` | List shared product records, their users and Stories stale since their last check (alias: pdd contracts); local working files only. |
<!-- END GENERATED: cli-commands:contracts -->

Link `contracts/*.md` under `## Dependencies` in plain Markdown prompts; in JSON schemas (such as `state_schema` or an optional explicit Runtime interface), use `{"$contract":"contracts/phone-server.md#order_in"}`.
The Markdown section has a `### order_in` heading and one JSON code block;
headings with spaces also accept their normal heading fragment. JSON records use
`{"$contract":"contracts/records.json#/defs/order"}`. Local `title` and
`description` may accompany a reference; other constraint siblings are refused.
Use `"initial_world":{"$seed":"contracts/seed-world.json","set":{"/orders":[]}}`
for a shared starting world. Paths are relative to the repository root. Set
pointers apply in written order to a fresh world and may add an object's final
key; their parents must exist. Expected values and literal inputs stay literal.

`pdd test`, `pdd lint` and direct `pdd <PROMPT.md|STORY|.>` use expanded schemas/worlds, including uploaded bytes. A
missing target stops before upload. Real schema `$ref` remains refused. Explicit
`pdd lint` skips inline schemas with fewer than three fields. It advises
about a differing copy only when the shared record has at least four fields and
the copy has the same fields or one extra/missing field. Equal three-field copies
can still move to references. Required-field lists and enum alternatives compare
without order; arrays inside literal values keep their order. Advice does not
fail a check. Expanded uploads keep the original JSON layout and key order.
Sync changes only selected schema values and an approved-to-draft status, using
an atomic file replacement that refuses concurrent edits and unsafe paths. Listing uses actual Check
history, never lint as a check; no baseline is shown as not checked/unavailable.
Only Stories using a changed record become stale because of that record. A
Story stays current when you check one of its tests or include it in a larger
batch without changing its files.

Editing a contract never approves a prompt; review the sync preview and diff as
usual.

## Product plans

<!-- BEGIN GENERATED: cli-commands:product -->
| Command | What it does |
|---|---|
| `pdd product status [--json] [--through prompt-pr\|code]` | Count Stories by part and slice from the product plan; --through prompt-pr\|code selects the completion target; no interpreter calls. |
| `pdd product next [--through prompt-pr\|code]` | Show ready planned runs and their start commands; --through prompt-pr\|code selects the completion target; no interpreter calls. |
| `pdd product start RUN [--no-run] [--agent codex\|claude\|gemini\|agy\|ENTRY] [--through prompt-pr\|code] [--base BRANCH]` | Create or reuse the scoped run issue and print a /pdd handoff prompt; --no-run only prepares the issue; --through prompt-pr\|code sets the completion target; --base selects an existing origin branch; ENTRY is a name from ~/.config/pdd/agents.json. No interpreter calls. |
| `pdd graph` | Read native dependencies and saved reviews without AI. |
| `pdd graph --open` | Open the local viewer. |
| `pdd graph --issue N` | Select a root issue. |
| `pdd graph --open --issue N --repo OWNER/REPO` | Open a selected issue in an explicit repository, including outside a checkout. |
<!-- END GENERATED: cli-commands:product -->

See [Build a whole product](build-a-whole-product.md).

`pdd graph` reads the saved dependency graph; `pdd graph --open` opens its viewer. Use `pdd graph --issue N` to select an issue, or `pdd graph --open --issue N --repo OWNER/REPO` to select a repository explicitly.

## Prompt review and approvals

Show prompt and Story changes in chat or on a GitHub pull request before asking for approval. The person reviews the diff and replies in chat or in GitHub PR review. Questions, change requests, and earlier messages are not approval. Agents never invent a person's decision, decide expected values, or merge without explicit permission.

## Prompt coverage and native-only declarations

Plain Markdown prompts are checkable by default; the interpreter synthesizes and caches their Runtime interfaces on demand. For pure OS, network, database or byte-level plumbing with `0` Runtime Stories, declare YAML frontmatter at the top of the prompt (`kind: native-only` and a nonblank `reason` naming an effect the bound ports in [Ports and CLI](../skills/pdd/references/ports-and-cli.md) cannot fake). Prompts with an embedded Runtime interface block remain supported (`partial` or `native-only`). A checker reviews a native-only reason. Checks show `not run: <reason>`, with no passing result. Other selected tests can run.

Test output and saved PR evidence include prompt coverage counts. Text uses `Runtime coverage: N of M prompts checkable, K native-only` for native declarations and `Interpreter coverage` otherwise. A response with only passed and busy checks uses `Runtime coverage` and retains all coverage counts. Native-only rows retain their paths and reasons, including all-local selections. Invalid native-only scenarios retain refusal details as `not run (broken-test)` and are never uploaded.

Saved reads preserve native-only outcomes and reasons while other selected rows wait for lint or complete it. Local lint also saves coverage and omission evidence when another selected row is refused before upload. These local results can be read without authentication. Temporary lint failures retain local paths, reasons, refusals and coverage in text and JSON, and return exit 5. Named lint targets include only executable scenarios present in the uploaded archive. The files preview uses that same selection and shows native omissions with their reasons.

M includes unreadable, stale and invalid prompts. Checkable means a valid plain Markdown prompt or a valid current full or partial declaration; it does not mean that all module behavior has passed.

Runtime refusals retain a reported field pointer and rule. A supplied rule also stays visible when the field is unknown, beside the field-unknown note. If the server gives only `invalid-interface`, pdd reports any local schema findings separately. When there is no local finding, it says that the Runtime did not identify the field. No inferred cause is presented as a server diagnosis.

## Explain resource bindings

Run `pdd test --explain-bindings STORY` before a check to inspect the local
binding plan. Add `--json` for `pdd.binding-plans.v1` with a `plans` array.
Each plan names the test, Story, executable closure for each step, and every
resource operation. Candidates show exact selection, wrong resource name, wrong
operation, invalid lookup, or a prompt outside the boundary or dependency
closure. Exit 4 means a binding is missing; exit 0 means the local plan has no
missing binding. This command does not establish a service compatibility pass.
It reads no token, sends no request, and saves no batch or queue ticket.

A Story can narrow its executable scope with one dedicated block:

````markdown
```pdd-boundary
prompts/cli.prompt.md
```
````

Use the exact opening and closing fence lines shown above, with blank lines or
file ends beside the block. The block must be at top level, outside every other
fence, list and HTML block. Use only LF or CRLF line ends throughout the Story.
A bare CR, vertical tab, form feed, U+001C–U+001E, NEL (U+0085), U+2028 or U+2029
anywhere in the Story keeps the full closure with reason `unsupported-line-ends`
and the note `boundary not applied: unsupported line ends`. List one
repository-relative prompt path per line,
including the entry and every executable Runtime call target. Paths use letters,
digits, underscores, hyphens, dots and slashes, with no whitespace, blank lines,
empty/dot/parent components, fragments, escapes or Markdown link syntax. Each
listed member adds its resources even when no Runtime call reaches it.

Only this block can narrow the closure. Markdown links, headings and reference
definitions elsewhere never remove an edge. A Story with no block, two blocks,
an invalid path or an unreadable member keeps its full dependency closure,
including context resource requirements. The plan includes a named
`boundary-not-applied` note with the reason. A `Runtime boundary` heading without
a valid block gives `boundary not applied: use the pdd-boundary block`. Unsupported
fences, blocks inside fenced examples and uncertain HTML contexts also keep the
full closure. No partial block is applied.

With a valid block, context outside the boundary keeps its prose in the upload
but omits its Runtime interface. Files on disk do not change. An actual call
outside an applied boundary refuses locally with `binding-boundary-invalid`;
expand the block only if the Story requires that behavior. Several Stories keep
the union of their boundaries and each Story's own plan. Adding a Story cannot
remove another Story's required edge. A Story whose boundary is not applied
prevents interface removal from the combined upload. Workspace permissions still
apply to all required reads.

Fix the smallest named cause: correct the fixture resource/operation key, add
the required binding, or declare the Story boundary. Step overrides replace
same-key scenario bindings. The plan never prints fixture arguments or replies.
If the service refuses an exact fixture selected locally, the result retains
both the service report and `binding_diagnostics` with
`server-binding-disagreement`. Ask the compatibility owner to diagnose selection
before retrying. A local match never replaces a service refusal with a pass.


## Whole-product Prompt Interpreter

- `pdd --product [--parts PARTS] [--journey JOURNEY] [--max-calls N] [--no-open] [--no-wait]`
- `pdd test --journeys [JOURNEY] [--max-calls N]`

Product mode combines the selected parts' maps and starting data in one upload.
Parts without screens retain their data and planned background operations.
Each part keeps separate screen state. Cross-part navigation and background
operations follow the authored maps and product plan. Shared world/seed files
are optional. Authored project files are unchanged. A product requires at least
one screen and one selected Story/scenario. Select parts with a comma-separated
list. Journey names match complete IDs: J1 does not select J10.

The interpreter must advertise product-parts-v1. Otherwise product setup stops
before upload with an upgrade explanation. Step labels use admitted product
ownership; unnamed operations remain unlabeled. Normal Story sessions keep their
existing behavior. Reopening a product retains its original selection and world;
use --new to deliberately replace it. Unknown requests must be reconciled first.
### Inspect a call cap before paid work

Run `pdd lint --remote STORY --max-calls 25` to inspect a selected cap with 0 AI calls.
The interpreter reports each step's catalog cost and a structural test estimate.
For example, an estimate of 29 calls against cap 25 produces an advisory warning.
The cap stays 25. This does not change paid Check admission or guarantee actual
calls or completion. Resource continuations are not included in the estimate.

Text and `--json` retain source, engine and configured maximum information.
JSON rows expose the server's `call_preflight`; the result exposes
`call_preflight_context` and the separate `call_preflight_requested_cap`.
Unknown analysis stays unknown. Missing or inconsistent source, engine or cap
association cannot support a fit claim. An interpreter without
`lint-call-preflight` support refuses an explicitly selected lint cap before
submission. Ordinary remote lint without a cap remains available. Offline `pdd lint`
(without `--remote`) does not accept `--max-calls`. Reading a saved standalone lint never starts a paid check.
