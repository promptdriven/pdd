# CLI reference

Your agent runs `pdd` for you, so you rarely type these commands. This page starts with a short cheat sheet. Every command comes after it.

To see the same list in your terminal, run `pdd --help` or `pdd <command> --help`. Not installed yet? See [Install](USAGE.md#1-install).

## Everyday cheat sheet

| Command | Use it to |
|---|---|
| `pdd setup` | Install the PDD skill for your agents and offer repository setup in an interactive Git worktree. |
| `pdd doctor` | Check your install. It prints the fix for each problem. |
| `pdd status` | See the prompts, Stories and tests of this repo. It works offline. |
| `pdd .` | Open a live preview of the whole project (or bare `pdd` with `"entry"` in `pdd.json`). |
| `pdd test` | Check your Stories against your prompts. |
| `pdd prove` | Check that the real code does what the prompts say. |
| `pdd update` | Update pdd and the skill. |

`pdd <PROMPT.md|STORY|.>` and `pdd test` use approved ready local code offline when available, and run on the Prompt Interpreter with a [sign-in](USAGE.md#2-sign-in-for-live-previews-optional) otherwise. The other five need no account.

## All commands

The command tables on this page come from the command catalog of pdd. To refresh them, run `PDD_WRITE_CLI_DOCS=1 cargo test -p pdd-cli --test docs`. Do not edit them by hand.

| Group | Commands |
|---|---|
| [Set up your machine and repo](#set-up-your-machine-and-repo) | `pdd setup`, `pdd init`, `pdd status`, `pdd owner`, `pdd update`, `pdd install`, `pdd doctor` |
| [Check, run and prove prompts](#check-run-and-prove-prompts) | `pdd lint`, `pdd draw`, `pdd test`, `pdd prove`, `pdd <PROMPT.md\|STORY\|.>` |
| [Autopilot on this machine](#autopilot-on-this-machine) | `pdd autopilot`, `pdd metrics` |
| [Prompt Interpreter MCP tools](#prompt-interpreter-mcp-tools) | `pdd mcp` |
| [Other commands](#other-commands) | `pdd help`, `pdd --version`, `pdd completion`, `pdd jobs`, `pdd vector export` |
| [Advanced](#advanced) | `pdd accounts`, `pdd billing` |

## Set up your machine and repo

<!-- BEGIN GENERATED: cli-commands:setup -->
| Command | What it does |
|---|---|
| `pdd setup [--yes] [--agent LIST] [--prompt-space] [--skills-dir PATH] [--skip-repo]` | Set up this machine in 6 steps: prerequisites, Prompt Interpreter access, coding agents, PDD Cloud accounts, skills with MCP and the Prompt Space default, then the steps still left for you. --yes answers yes to every machine setup question, with or without a terminal, and never signs in for you. --agent codex,claude installs those agents. --prompt-space reapplies the Prompt Space notes for detected agents. In an interactive Git worktree outside CI, setup also offers repository setup; --skip-repo skips it. |
| `pdd init` | Add or refresh the four-line Prompt Space first block in this repository's AGENTS.md (and CLAUDE.md when Claude Code is detected or CLAUDE.md exists), mark .pdd/cards/** and *.prompt.svg as generated in .gitattributes, and report detected language and test command; never edits root .gitignore. |
| `pdd status [PATH...] [--json]` | Show a compact offline overview of prompts, Stories, tests, file ownership and pdd.json verify paths. No network or AI calls. |
| `pdd status --files [--all] [--json]` | List discovered prompts, Stories, tests and orphans offline (groups folders with >20 items unless --all or --json is set; zero preflight or AI calls). |
| `pdd status --changed [PATH...] [--from RANGE] [--branch] [--all] [--check] [--json]` | Inspect changed code files against their owning prompts and changed symbols using local Git and working files only (read-only, zero AI calls). --from, --branch, or --check implies --changed; --check fails with exit 1 on broken ownership links or stale legacy hashes. |
| `pdd status --graph [--no-git]` | Print the repository's architecture graph (pdd.arch-graph.v1) as JSON: prompts, contracts, drawings, Stories, scenarios, and owned code, and the links between them (0 AI, 0 network, read-only). Takes no targets. |
| `pdd owner <file...> [--json]` | Show which prompt owns each file from top-of-file Prompt: comments (including Generated from comments); local files only. |
| `pdd update [--dry-run] [--json]` | Update pdd and refresh skills and the managed runtime client. Use --dry-run or --json to preview CLI and runtime-client releases without installing. |
| `pdd install <tool> [--yes] [--dry-run] [--json]` | Install optional companion tools (supported: herdr). Checks whether the tool is already installed before running the official platform installer; asks [y/N] on an interactive TTY unless --yes is passed; pass --dry-run to preview the command without executing. |
| `pdd doctor [--json]` | Run read-only health checks for Node (>= 22.16.0), competing pdd installs, login-shell PATH splits, legacy shell blocks, agent skills, MCP configs, instruction blocks, gh sign-in, OS hosts-file overrides, and bounded strict-TLS Cloud Accounts reachability. Exits 0 when healthy, 1 when actionable issues are found. |
| `pdd request-access [--accept-terms --use-case CASE] [--email EMAIL] [--json] \| --status [--json] \| --wait [--json]` | Request PDD Cloud access, supply a deliverable contact email for approval notices, check waitlist status, or wait for review. |
| `pdd telemetry [--json]` | Show coding-agent timing sync status (local ~/.pdd/telemetry.json, PDD_TELEMETRY env override, and PDD Cloud preference). Only active time numbers are shared — never code, prompt text, or file names. |
| `pdd telemetry status [--json]` | Show coding-agent timing sync status (local ~/.pdd/telemetry.json, PDD_TELEMETRY env override, and PDD Cloud preference). |
| `pdd telemetry off [--json]` | Disable coding-agent timing sync locally (~/.pdd/telemetry.json, mode 0600) so pdd test never reads local coding-agent logs or uploads turns, and sync account opt-out to PDD Cloud when signed in. |
| `pdd telemetry on [--json]` | Re-enable coding-agent timing sync locally (~/.pdd/telemetry.json, mode 0600) and sync account preference to PDD Cloud when signed in. |
| `pdd uninstall [--yes] [--dry-run] [--verbose] [--skills-dir PATH]` | Cleanly remove PDD skills, MCP registrations, managed runtime-client cache, PDD state folder, and legacy shell blocks without touching your own ~/.claude or ~/.codex data. Summarizes cache/state directories by path, file count, and size by default; pass --verbose to list every individual file. |
<!-- END GENERATED: cli-commands:setup -->

`pdd update` uses npm for npm and Volta installations. For user-owned Python tool installations, it runs `uv tool upgrade pdd-cli` or `pipx upgrade pdd-cli` and then runs `pdd setup --update` from that installation. If the package manager is unavailable or the upgrade fails, PDD prints the command to run manually. For plain pip installations, run `pip install -U pdd-cli`.

`pdd update --dry-run` previews the CLI release or Python upgrade command and checks separately for a compatible managed `@promptdriven/runtime-client` release. The preview reports the same managed release that `pdd update` selects. `pdd update --json` runs the same read-only preview with separate `cli` and `runtime_client` fields.

While a newer npm release is publishing, PDD uses the latest version npm has available and tells you when to retry. On supported platforms, it also reinstalls the current npm version if its native package is missing. To run the latest `main`, build it with Rust: `cargo install --locked --git https://github.com/promptdriven/pdd pdd-cli pdd-accounts`.

`pdd setup` runs 6 steps: prerequisites (`git`, Node.js 22, `gh`), Prompt Interpreter access, coding agents, PDD Cloud accounts, skills with MCP and the Prompt Space default, and a `Next` block. On a terminal it asks before each install. `--yes` answers yes to every machine setup question, with or without a terminal: it installs missing prerequisites (running `apt-get update` first, and `sudo -n` when you are not root), installs the agents you name with `--agent codex,claude`, registers MCP, and writes the Prompt Space notes for detected agents even when access is unavailable. Setup never signs in to GitHub, requests access, or logs in to an agent for you. It prints those steps as exact commands that work without a terminal, for example `gh auth login --web --git-protocol https --hostname github.com`, with a note when you must open a link or enter a code. It tells an AI agent to run them with you, one at a time. The access request accepts the Terms of Service, so its step first asks the agent to show you the Terms and gives `pdd request-access --accept-terms --use-case personal` only for after you agree. Installing Codex and Claude Code and adding a PDD Cloud account for each are recommended steps and count too. The last line is `Setup complete.` or `Setup incomplete: N steps left.` `pdd doctor` reports local setup steps, OS hosts-file overrides, and bounded strict-TLS Cloud Accounts reachability read-only. A signed-in doctor run shows `pdd request-access --status` as a cloud advisory when access is unverified locally. Setup includes that command in Next when the live check fails or the request is pending. Each install prints one line with its command and keeps the package manager output in a log file, whose path appears when the install fails. Set `PDD_SETUP_NO_INSTALL=1` to list install commands without running them.

Setup offers to write the Prompt Space notes for detected agents even when access is unavailable. The terminal prompt defaults to yes and `--yes` writes the notes automatically. The notes help agents guide you through checking and finishing access before writing code. Run `pdd setup --prompt-space` to reapply them. If you skip the notes and all other steps are done, setup ends with `Setup incomplete: Prompt Space notes were skipped.` Use `--skills-dir PATH` to select a custom skill folder. The repository step has its own confirmation, and `--yes` does not answer it. When stdin and stdout are terminals, `CI` is unset or empty, and you are in a Git worktree, setup lists the files it would create or update and asks `Apply repository setup? [Y/n]`. Enter accepts. Type `n` or send EOF to skip the changes. Pass `--skip-repo` to omit the offer. Setup offers repository changes only when there are files to change.

Run `pdd init` to set up repository instructions explicitly, including in scripts and CI. It works from any directory in the Git worktree and uses the current directory outside Git.

`pdd status` and `pdd owner` only read and make no network call and no AI call. `pdd doctor` only reads and makes no AI call, checking local setup, the OS hosts file, and bounded strict-TLS Cloud Accounts reachability without sending auth headers.

`pdd install herdr [--yes] [--dry-run] [--json]` installs Herdr Mission-Control by downloading its official platform installer (`https://herdr.dev/install.sh` on Linux/macOS or `https://herdr.dev/install.ps1` on Windows) to a temporary file and running it fail-closed. It checks `PATH` (and `~/.local/bin/herdr`) first and skips re-installing when `herdr` is already present. On an interactive terminal, it previews the command and asks `[y/N]` unless `--yes` is passed. Pass `--dry-run` to preview the command without spawning anything, or `--json` for structured JSON output.

More detail: [Setup, skills and health checks](cli-internals.md#setup-skills-and-health-checks), [Inspect authored files](cli-internals.md#inspect-authored-files), [Find the prompt that owns a file](cli-internals.md#find-the-prompt-that-owns-a-file), [Inspect changed code files](cli-internals.md#inspect-changed-code-files-against-owning-prompts).

## Check, run and prove prompts

The forms that people use most:

| Command | What it does |
|---|---|
| `pdd lint` | Fast offline check of prompts, Stories, and tests |
| `pdd lint --diff origin/main` | Offline lint plus diff checks against `main` |
| `pdd test` | Check all Stories on the Prompt Interpreter |
| `pdd test place-order` | Check one Story |
| `pdd test --lf` | Re-run the last failures |
| `pdd test --files` | List the exact files a check uploads (offline) |
| `pdd test --read` | Read saved results |
| `pdd place-order` | Open one Story in the live preview |
| `pdd .` | Open the whole project (or `pdd.json` `"entry"`) in the live preview |
| `pdd --stop place-order` | Close the preview link for that Story |
| `pdd prove --base origin/main` | Prove the code against `main` |
| `pdd prove contrast --base origin/main --test CMD --expect TEXT` | Prove a regression on base and its fix on head |

`pdd lint` and `pdd prove` run on your machine. `pdd test` and `pdd <PROMPT.md|STORY|.>` (or bare `pdd` when root `pdd.json` sets `"entry"`) use approved ready local code offline when available and fall back to the Prompt Interpreter with your `gh` sign-in. A preview link ends after 24 hours. Keep the link private: anyone who has it can use it.

`pdd prove` uses merge-base verification config by default. Use `--trust-worktree` to try local changes. `pdd prove` prints a reminder when the repository has a `.pdd/live-test.md` runbook. [Live testing](workflows.md#live-testing)

<details>
<summary><b>Every form of <code>pdd test</code>, <code>pdd lint</code>, <code>pdd prove</code> and <code>pdd &lt;PROMPT.md|STORY|.&gt;</code></b></summary>

<!-- BEGIN GENERATED: cli-commands:interpreter -->
| Command | What it does |
|---|---|
| `pdd test [PATH\|STORY...] [--lf] [--cache-clear] [--fresh] [--no-open] [--no-repo-metadata] [--json] [--verbose] [--details] [--timeout MIN] [--batch-timeout MIN] [--maintenance-timeout SEC] [--fail-fast] [--max-calls N]` | Use approved local code when ready. --ci rejects stale code. --approve-workspace trusts the current workspace commands. --no-jit and --interpreter-only force hosted checks. Check stories or individual scenario JSON files (tests/<file>.json) on the Prompt Interpreter with your gh login. --no-open skips opening billing in a browser; --no-repo-metadata (or PDD_NO_REPO_METADATA=1 / PDD_TELEMETRY=0) suppresses X-PDD-Repo-Slug and X-PDD-Project-Id headers. The check automatically reconciles stale prior reservations when present (fail-open with bounded timeout), reuses unchanged passing Stories from .pdd/cache/test/; --lf selects previous failures in scope or uses the normal selection when none match, --cache-clear clears .pdd/cache/test/ and requests fresh interpreter checks (fresh: true), --fresh does the same as --cache-clear (also accepted with --affected and --journeys), and --lf refuses both; sends selected PATH or STORY dependencies (every Story when you name none), waits for every check (no default limit in any shell; omit --timeout/--batch-timeout for unbounded wait, --timeout MIN caps each Story wait in minutes, --batch-timeout MIN caps the whole batch wait in minutes, --maintenance-timeout SEC bounds upstream maintenance waits in seconds, and --fail-fast stops immediately on maintenance) with a progress line every 30 s, then prints one table with report links. When --max-calls is omitted, default call caps are owned by the interpreter service; explicit --max-calls overrides the cap within 1 to 1000. |
| `pdd test <PATH\|STORY> [PATH\|STORY...] --scenario-only [--json] [--fresh]` | Check explicit scenario or Story targets without requiring sibling coverage. Reports omitted criteria and skips the Story pass cache and verification records. |
| `pdd test <PATH\|STORY> --step STEP_ID [--step STEP_ID...] [--json] [--verbose] [--details] [--max-calls N] [--max-total-calls N] [--timeout MIN] [--batch-timeout MIN] [--maintenance-timeout SEC] [--fail-fast] [--no-restart-replacement] [--no-open]` | Run only the named step_id subset of one scenario on the Prompt Interpreter without editing files on disk. Strictly diagnostic: disables local .pdd/cache/test/ reads and writes, marks results as a diagnostic subset (not a full Story pass), and never writes .pdd/records/ verification evidence. |
| `pdd test --target code [PATH\|STORY...] [--affected [--base REF]] [--verbose] [--json]` | Run Story or individual scenario JSON (tests/<file>.json) cases against declared CLI, HTTP, or MCP code targets without AI calls. With --affected [--base REF], prompt-only diffs skip code execution cleanly (exit 0) and code diffs run only scenarios owned by changed code modules (falling back to full on shared config or unowned code). |
| `pdd test --target both [STORY...] [--fresh] [--max-calls N] [--timeout MIN] [--verbose] [--json]` | Run the same Story cases on declared code, then on the Prompt Interpreter (with --no-jit enforced), and report every step and criterion where the two disagree. The interpreter side always asks the service, because a saved pass does not keep what it measured; --fresh also skips the service's own saved answers. |
| `pdd test --blind-build [STORY...] [--builds 1\|2] [--agent NAME] [--timeout MIN] [--json]` | Build CLI or HTTP code from the prompts alone with fresh agents that never see the cases or the code, run the Story cases on it, and with 2 builds compare both builds on every case, decision and probe input. |
| `pdd test --blind-build --resume ID [--timeout MIN] [--json]` | Continue the unfinished agents of a blind build run from their checkpoints, then check and compare again. |
| `pdd test --jit [STORY...] [--offline] [--json]` | Opt-in Client JIT Check through the local Client JIT host: steps with a validated local artifact run on this machine (0 AI calls), other steps run on the Prompt Interpreter with your gh login, and interpreter compile hints build new local artifacts. --offline runs only local artifacts and makes no network call. Needs Node.js >= 22.16.0 (offline Rust commands such as lint, draw, status, and prove run without Node). --no-jit forces the ordinary Prompt Interpreter Check, including when local code is ready. |
| `pdd test --affected [--base REF] [--cache-clear] [--json] [--details] [--timeout MIN] [--max-calls N]` | Check every affected Story with conservative full fallback and a separate historical baseline report; required full-pass gates still apply. --base REF selects the Git merge base with REF. Also accepts --fresh and --batch-timeout MIN. |
| `pdd test --affected --files [--base REF] [--json]` | Dry-run affected Story selection and list the exact upload files and byte sizes for affected Stories; --base REF selects the Git merge base with REF. 0 AI calls, 0 network calls. |
| `pdd test --journeys [JOURNEY] [--max-calls N]` | Check all root product journeys or one journey. Also accepts --fresh and --batch-timeout MIN. |
| `pdd test [PATH\|STORY...] [--mock] [--command-manifest PATH] [--allow-live-writes] [--dangerously-skip-permissions] [--real NEED] [--sandbox os\|vm] [--agent-sandbox] [--json] [--details] [--timeout MIN] [--max-calls N]` | Run real sandboxed local proof by default when pdd.json declares matching Live-local proof_clauses (OS, native Windows, VM, or --agent-sandbox); pass --mock for mocked-only Prompt Interpreter checks. --command-manifest optionally narrows local commands (--allow-live-writes enables manifest writes with a fresh terminal yes confirmation). Keep any manifest excluded from uploaded Git source. |
| `pdd test [PATH\|STORY...] [--max-total-calls N] [--no-restart-replacement] [--single-request] [--max-calls N] [--timeout MIN] [--json]` | Cap logical interpreter calls across all selected Stories and any permitted service-restarted replacement (--max-total-calls 1..999999), decline automatic service-restarted replacement (--no-restart-replacement; saved across --read and --retry), or bound one selected scenario to at most one check submission (--single-request; stops on the first terminal capacity refusal without submitting another request ID). Also accepted with --affected, --journeys and --batch-timeout MIN. |
| `pdd test --read [BATCH\|CALL_ID] [--json] [--details] [--timeout MIN]` | Read saved results (--details includes step and check detail, outputs, errors, calls and draft interfaces; also accepts --batch-timeout MIN); a normal Check held for lint may continue its original checks. Other reads send no work. |
| `pdd test --retry BATCH [--json] [--details] [--timeout MIN]` | Retry only confirmed unstarted checks from a saved batch, with the same source and call caps (also accepts --batch-timeout MIN); preserve completed and uncertain runs. |
| `pdd test --reconcile REQUEST_ID\|BATCH [--json]` | Read-only reconciliation of a historical CHECK request UUID against the Prompt Interpreter, or reconcile unresolved prior reservations for a saved local batch ID without replaying checks. |
| `pdd test --reconcile-stale [--json]` | Reconcile unresolved stale prior batch reservations for this repository, settling confirmed receipts or expiring reservations past TTL without replaying checks. |
| `pdd test --explain-bindings [STORY...] [--json]` | Explain local resource edges, fixture selection and repairs before any paid call. |
| `pdd test --stale [--files] [--target code\|both] [PATH\|STORY...] [--no-open] [--json]` | Use content-hash verification records under .pdd/records/ to preview (--files) or run only complete Stories that are missing, stale (including scenario-only edits), or unproved; prints already-proved vs outstanding counts and exits 0 with 0 AI calls when all Stories are proved. |
| `pdd test --files [PATH\|STORY...] [--json]` | List the exact selected upload files and byte sizes for Stories or individual scenario JSON files (tests/<file>.json); no network. |
| `pdd test --screen URL --drawing PATH [--look] [--full-page] [--json]` | Compare a real page with its drawing at the drawing viewport in installed headless Chrome/Chromium (--look also checks main colors, painted boxes and spacing within tolerance; --full-page includes visible below-the-fold scrollable page content); no AI or interpreter calls. |
| `pdd lint [TARGET...] [--fix] [--no-fix] [--diff [BASE]] [--base REF] [--no-git] [--fail-on-warning] [--max-warnings <N>] [--json]` | Run offline file and runtime admission checks (0 AI, 0 network). Plain local pdd lint automatically applies safe deterministic fixes (syncing prompt cards, trailing newlines, and unambiguous relative link path/case normalization) while staying strictly read-only in CI (CI/GITHUB_ACTIONS), scoped slice workers, sparse checkouts, and with --no-fix. --no-fix opts out into read-only local checks (emitting a 1-line non-blocking Info summary for missing/stale cards). --fix additionally inserts missing product/design.md links on UI prompts and rewrites unambiguous repo-root links, then re-runs lint. --diff compares changes against BASE (or --base REF; --base implies --diff). Falls back to a .gitignore-aware filesystem walk when .git is absent or --no-git is passed. --max-warnings N sets a nonnegative limit, and --fail-on-warning sets a limit of 0 even when both are given. Exits 0 when the check passes, 1 on offline errors or when warnings exceed the limit, and 2 on invalid arguments or base ref. |
| `pdd lint --ai [TARGET...] [--diff [BASE]] [--base REF] [--provider NAME] [--fail-on-warning] [--max-warnings <N>] [--json] [--timeout MIN]` | Recommended read-only AI prompt and Story review after offline checks: runs adaptive checklists, verified file:line quotes, and a fresh second-eyes verifier. --diff compares changes against BASE (or --base REF; --base implies --diff). --provider accepts auto (default), codex, claude, agy, pdd-codex, pdd-claude, pdd-agy, or an entry in ~/.config/pdd/agents.json (alias: --agent). Exit 1 on offline errors or when offline warnings exceed the limit, and 2 on invalid arguments. AI findings and provider availability are advisory. |
| `pdd lint --remote <PATH\|STORY> [PATH\|STORY...] --scenario-only [--json] [--details]` | Lint explicit scenario or Story targets without requiring sibling coverage (0 AI calls). |
| `pdd draw [PATH...] [--check] [--theme auto\|light\|dark] [--out-dir PATH] [--verbose] [--json]` | Render deterministic SVG cards into .pdd/cards/ and update the prompt image links offline (0 AI, 0 network). --check verifies layout validity, links, and freshness without writing files (exits 1 on missing, stale, orphan, or invalid cards; pass --verbose for the full 10-column SVG layout-telemetry table). Prompts without an I/O table are skipped cleanly. |
| `pdd prove [--base REF] [--focused [CMD]] [--include-untracked] [--trust-base \| --trust-worktree] [--isolated] [--require-clean] [--timeout MIN] [--verbose] [--json]` | Run diff-scoped offline lint, diff hygiene, matched verify.checks, and repository tests against REF. Use merge-base configuration by default (--trust-base). Opt in to local configuration with --trust-worktree. --isolated runs in a disposable Git worktree. --include-untracked includes non-ignored untracked files. --focused skips full tests or runs CMD with --trust-worktree. --require-clean requires a clean checkout. --timeout MIN overrides verify.timeout_minutes and the 10-minute default. Exits 0 Proved, 1 Failed, 2 Usage, 3 Not proved. |
| `pdd prove [--mock] [--dangerously-skip-permissions] [--real NEED] [--sandbox os\|vm] [--agent-sandbox] [--check-mutations] [--json]` | Run automatic sandboxed local proof for declared live-local clauses (OS, native Windows, VM, or --agent-sandbox). --mock skips the local sandbox stage (marking required Live-local clauses Not proved); --dangerously-skip-permissions uses server-signed skip mode and queues unapproved items; --real NEED requests fresh biometric or passkey approval; --check-mutations verifies that removing prompt rules fails owning Stories. Exits 0 Proved, 1 Failed, 2 Usage, 3 Not proved. |
| `pdd prove --base REF --test CMD --expect TEXT [--expect-match MODE] [--exact-base \| --no-overlay] [--overlay GLOB] [--setup CMD] [--include-untracked] [--require-clean] [--timeout MIN] [--json]` | Compatibility form of pdd prove contrast. It accepts the same contrast options. |
| `pdd audit --blind [--dry-run] [--export-bundle PATH] [--base REF] [--endpoint URL] [--mcp-url URL] [--cli-bin PATH] [--inject-canaries] [--cold-start-sla-ms MS] [--require-repro] [--provider NAME] [--model M] [--effort E] [--timeout MIN] [--json]` | Run the mechanically isolated blind-consumer oracle against public deliverables only (PRD, README, product/map.md, docs, and contracts), excluding internal code, private tests, prompts, user_stories, symlinks, and .git. Records a deterministic blind_surface_manifest SHA-256, runs live black-box discovery probes and optional read-only AI review inside a read-only sandbox, enforces --require-repro, and persists verifiable receipts for pdd prove. Exits 0 Proved, 1 Failed, 2 Usage, 3 Not proved. |
| `pdd prove contrast --base REF --test CMD --expect TEXT [--expect-match MODE] [--exact-base \| --no-overlay] [--overlay GLOB] [--setup CMD] [--include-untracked] [--require-clean] [--timeout MIN] [--json]` | Run CMD in isolated base and head worktrees. Prove that it fails on base with the expected substring, regex, or nonzero exit and passes on head. --exact-base or --no-overlay runs base without overlaying modified tests. --overlay adds extra files alongside changed tests. --setup runs before each test. --require-clean requires a clean checkout. Exits 0 Proved, 1 Failed, 2 Usage, 3 Not proved. |
| `pdd [OPTIONS] <PROMPT.md> [ARGS...]` | Use ready local code or the Prompt Interpreter. --dev permits pinned unverified edits. --door-check rolls back a local --call. --no-jit and --interpreter-only force the Interpreter (options before the file belong to pdd; trailing args pass verbatim to CLI or typed prompts except --help or -h with no program args, which shows pdd help; use -- --help for the program's own help or -- to force passthrough). Direct CLI prefix options: --fresh, --data FILE, --show-data, and -q/--quiet (plus prefix --interactive or --wait before the file to opt into interactive waiting; trailing --interactive/--wait after a prompt file pass verbatim to the program). Session options (without trailing program args): --new, --page, --cli, --shell, --serve [PORT], --host-mode mcp-app\|web\|embed, --surfaces CSV, --allow-origins CSV, --trust-proxy, --serve-token TOKEN, --serve-header NAME, --auto-rollover, --max-calls N, --tab, --no-open, --no-wait, and --stop. |
| `pdd <PROMPT.md\|STORY\|.> [--max-calls N] [--maintenance-timeout S] [--fail-fast] [--tab call\|screen\|terminal\|world] [--new] [--fresh] [--no-open] [--no-repo-metadata] [--no-wait] [--interactive] [--wait]` | Run the prompt, Story, or whole project (.) using ready local code when available or automatically on the Prompt Interpreter (bare pdd and pdd . launch root pdd.json "entry" when configured): a command-line program runs locally or opens a shell, HTTP routes start on localhost with an example request, screens open the local or Prompt Interpreter Screen page, and typed operations open its Form tab. Hosted runs use your gh sign-in; sessions end after 24 hours and default to 400 calls (--max-calls 1..10000; server default owner ceiling 1000 unless configured higher). --fresh requests uncached execution; --no-repo-metadata (or PDD_NO_REPO_METADATA=1 / PDD_TELEMETRY=0) suppresses X-PDD-Repo-Slug and X-PDD-Project-Id headers; --no-wait exits after printing the ready URL/shim (default in headless/CI/agent environments unless --interactive, --wait, or --shell is passed; pass --interactive/--wait before a .prompt.md file so trailing flags reach the program). |
| `pdd <STORY\|.> [--mock] [--command-manifest PATH] [--allow-live-writes] [--real NEED] [--sandbox os\|vm] [--agent-sandbox] [--new] [--max-calls N] [--tab call\|screen\|terminal\|world] [--no-open]` | Run a Story or project session with sandboxed local proof by default when pdd.json declares matching Live-local proof_clauses (OS, native Windows, VM, or --agent-sandbox); pass --mock for mocked-only runs. --command-manifest optionally narrows local commands (stays in the foreground; --allow-live-writes enables manifest write commands with fresh terminal yes confirmation). |
| `pdd <PROMPT.md\|STORY\|.> --page [--new] [--fresh]` | Open the browser page for ready local HTTP code or the Prompt Interpreter explicitly. |
| `pdd <PROMPT.md\|STORY\|.> --cli [--shell] [--max-calls N] [--new] [--fresh]` | Run your program in your terminal using ready local code or a Prompt Interpreter session; prints a PATH line, or opens a shell with --shell. Use --shell alone to open the shell. |
| `pdd <PROMPT.md\|STORY\|.> --serve [PORT] [--host-mode mcp-app\|web\|embed] [--surfaces CSV] [--allow-origins CSV] [--trust-proxy] [--serve-token TOKEN] [--serve-header NAME] [--auto-rollover] [--max-calls N] [--new] [--fresh]` | Serve HTTP routes, managed multi-surface previews, or plain-prose UI screens (render / handle_event) via ready local HTTP code or your Prompt Interpreter session on 127.0.0.1 (port 0..65535, default 8080; 0 picks an ephemeral port). --host-mode <mcp-app\|web\|embed> selects the managed host mode (requiring --serve, bypassing plain-UI auto-selection, reading trusted pins/views from PDD_TRUSTED_HOST_CONFIG or absolute PDD_TRUSTED_HOST_CONFIG_FILE, and failing closed when pins, capabilities, or audiences are invalid) and --surfaces CSV narrows admitted surfaces (non-empty comma-separated list; requires --serve and trusted host views). Opt-in --allow-origins CSV permits listed cross-origin clients (with CORS), --trust-proxy accepts forwarded Host headers from a local tunnel while binding 127.0.0.1, --serve-token (with optional --serve-header) gates requests behind a bearer or header token, and --auto-rollover extends the same session after budget exhaustion within the server owner ceiling. |
| `pdd <STORY\|PROMPT.md> --call <operation> [--input JSON \| --input-file PATH \| --stdin] [--prompt REL_PATH] [--fresh] [--new] [--max-calls N] [--no-repo-metadata] [--json] [--quiet]` | Invoke one operation on a Story or prompt headlessly via a ready local Door or the Prompt Interpreter without opening a browser or printing private hosted session URLs. Hosted runs reuse an open Prompt Interpreter session (or start a fresh one with --new), read JSON input (default {}), and emit strictly machine-readable JSON ({"ok": true, "result": ...} or {"ok": false, "error": ...}) on stdout with --json. |
| `pdd --save-last [STORY]` | Save the last terminal command and its output in the original Story test file. |
| `pdd --stop [STORY\|PROMPT.md]` | Stop the open Prompt Interpreter session for a Story, prompt, or run ID. |
<!-- END GENERATED: cli-commands:interpreter -->

</details>

### Managed preview environment

Set `PDD_TRUSTED_HOST_CONFIG` (inline JSON) or `PDD_TRUSTED_HOST_CONFIG_FILE` (absolute non-symlink JSON file path) when running `pdd <PROMPT.md|STORY|.> --serve [PORT]` with `--host-mode` or `--surfaces`:

```json
{
  "hostOrigin": "https://host.example.com",
  "audience": "player",
  "principal_session_id": "sess_player_1",
  "views": [{ "surfaceId": "player", "endpoint": "player-mcp", "audience": "player", "hostModes": ["mcp-app", "web"], "frameAncestors": ["https://host.example.com"], "admitted": true }]
}
```

### Exit codes

| Exit | `pdd test` says | What to do |
|---|---|---|
| 0 | passed | Nothing. |
| 1 | a check failed | Read the failed check. Usually the prompt is wrong, and your agent fixes it. A person decides the expected values. |
| 2 | command error | Run `pdd test --help`. |
| 3 | unknown or still running | Run `pdd test --read` later. Do not send the check again. |
| 4 | refused | Fix the named file or follow the printed reason, then rerun that Story by name. In a multi-Story batch, exit 4 outranks failed (1), so inspect every row. |
| 5 | not run | Sign-in, a busy server, an account without access, or an old pdd. Read the one line that pdd prints. See [Troubleshooting](TROUBLESHOOTING.md#live-preview-and-pdd-test). |

A multi-Story `pdd test` batch returns one exit code in precedence order: `3` (unknown) → `5` (not run) → `4` (refused) → `1` (failed) → `0` (passed), so exits `3`, `4`, or `5` can appear alongside failed Stories — inspect every row.

`pdd prove` exits 0 for Proved, 1 for Failed, 2 for a usage error and 3 for Not proved. `pdd doctor` exits 0 when your install is healthy, 1 when it finds a problem that you can fix, and 2 for invalid arguments.

More detail: [Tests on the PDD interpreter](cli-internals.md#tests-on-the-pdd-interpreter), [Cache and reuse](cli-internals.md#cache-and-reuse), [Waits, limits and results](cli-internals.md#waits-limits-and-results), [Lint rules and screen checks](cli-internals.md#lint-rules-and-screen-checks).

## Autopilot on this machine

Autopilot runs as the `/autopilot` skill (`$autopilot` in Codex) inside your coding agent. It defaults to native subagents and selects Herdr Mission-Control inside a live Herdr session. Use the skill argument `--no-herdr` or the profile setting `runner: subagents` to select native subagents. Read the [Autopilot guide](AUTOPILOT.md) for setup.

<!-- BEGIN GENERATED: cli-commands:autopilot -->
| Command | What it does |
|---|---|
| `pdd autopilot [--json]` | Show how to run the /autopilot skill ($autopilot in Codex) in your coding agent, with offline safety gates, setup, and metrics pointers. Autopilot selects Herdr Mission-Control inside a live Herdr session. |
| `pdd autopilot check-policy [--base REF] [--diff-ref REF] [--json]` | Read WORKFLOW.md, .pdd/autopilot/triage.md, and product/plan.md strictly from --base (default origin/main), validate schema hygiene and product_plan_max_tokens budget, and block protected paths across the diff, including deletions and both sides of renames. |
| `pdd autopilot verify-receipt --receipt PATH [--head-sha SHA] [--json]` | Verify a pdd.autopilot.receipt.v1 or pdd.autopilot.receipt.v2 JSON proof receipt against --head-sha (default git rev-parse HEAD): Prompt Space ancestor proof, repro-before, real-surface live-after commands, Full-Flow Live Coverage & Missed-Places Audit, and a cross-family independent blind SHIP verdict with 0 P0 and 0 P1 findings. |
| `pdd autopilot ship-check --receipt PATH [--base REF] [--diff-ref REF] [--head-sha SHA] [--ci-green] [--draft-only] [--json]` | Run check-policy, verify-receipt, CI status, and base-branch mode together: refuses auto-merge with observe_mode_inbox_only and prints a [SHIP] Founder Inbox card in mode: observe, and exits 0 in mode: auto only when policy, exact-SHA receipt, and --ci-green all pass. |
| `pdd autopilot preflight --worktree-dir PATH [--reclaim RECORD]... [--dry-run] [--lease-file PATH] [--exit-record PATH] [--deadline-seconds N] [--json] [-- COMMAND [ARG...]]` | Reclaim retired clean pushed worktrees, check the destination for the emergency disk limit, and optionally launch a worker command under an exclusive lease lock, deadline, atomic exit record, and trusted base workflow environment. |
| `pdd autopilot watch [--once] [--shadow] [--shadow-prd PATH] [--install] [--uninstall] [--max-concurrent N] [--draft-only] [--interval SEC] [--json]` | Run the level-triggered 24/7 Autopilot reconciler with full GitHub pagination, ETag caching, kernel flock leases, finish-first priority, North-Star PRD verification, and systemd or launchd unit installation. |
| `pdd metrics [--repo OWNER/REPO] [--tz IANA] [--day-start HH:MM] [--days N\|--weeks N\|--window DUR\|today\|yesterday] [--by day\|week] [--since ISO] [--until ISO] [--scope autopilot\|all] [--details] [--markdown\|--json] [--offline]` | Measure issue pool, taken rate, PRs, merge conversion, in-review backlog, regressions, and run outcomes across daily or weekly windows for any timezone and day boundary. |
<!-- END GENERATED: cli-commands:autopilot -->

Autopilot reads `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/triage.md`, and `product/plan.md` from the trusted base branch. `preflight` reclaims eligible worktrees before measuring disk, and `ship-check` blocks protected paths even in auto mode.

More detail: [Workflow configuration and playbooks](cli-internals.md#workflow-configuration-workflowmd-and-playbooks), [Execution pipeline and trust boundaries](cli-internals.md#tick-pipeline-worktrees-and-trust-boundaries), [Local state and personal profile](cli-internals.md#post-merge-circuit-breaker-and-local-state).

## Prompt Interpreter MCP tools

<!-- BEGIN GENERATED: cli-commands:mcp -->
| Command | What it does |
|---|---|
| `pdd mcp` | Serve approved local MCP code or Prompt Interpreter try_* tools plus native read-only and browser-gated billing, accounts, and access tools. --no-jit and --interpreter-only force the Interpreter. |
<!-- END GENERATED: cli-commands:mcp -->

`pdd setup` offers to connect these tools to your agent. Your agent then opens and runs the live preview for you and can inspect PDD Cloud billing, accounts, and access safely. The Prompt Interpreter tools are `try_open`, `try_state`, `try_run`, `try_observe`, `try_check` and `try_save_case`; the native read-only and browser-gated PDD Cloud tools are `pdd_billing_status`, `pdd_billing_packs`, `pdd_billing_history`, `pdd_billing_receipt`, `pdd_billing_claim_starter`, `pdd_billing_checkout`, `pdd_billing_setup_card`, `pdd_accounts_list` and `pdd_access_status`. More detail: [Prompt Interpreter MCP tools](cli-internals.md#prompt-interpreter-mcp-tools).

## Other commands

<!-- BEGIN GENERATED: cli-commands:other -->
| Command | What it does |
|---|---|
| `pdd vector export [INPUT] [--out PATH] [--story PATH] [--entry PATH] [--op OP] [--criterion ID] [--max-steps N] [--split] [--write] [--json]` | Convert formal test specs (pdd.formal-vectors.v1) or Quint ITF traces into pdd lint-clean Short JSON companion vectors offline (dry-run by default; pass --write with --out PATH to write files). |
| `pdd connect <need> [--must-match REGEX] [--scoped-token\|--separate-login]` | Connect a declared test-api secret to this repository via the signed OS keychain helper with server-signed passkey verification. |
| `pdd auto-approve on --owner <owner>` | Enable server-signed, path-independent skip mode for repositories owned by <owner> via passkey verification (forbids --unsafe-no-sandbox). |
| `pdd auto-approve off` | Disable skip mode immediately without passkey verification. |
| `pdd approvals [--approve] [--json]` | List pending skip-mode approval items, or approve all queued items together with one server-signed passkey verification. |
| `pdd jobs` | List active and waiting local Prompt Interpreter jobs on this machine without contacting the remote service. |
| `pdd door check PROMPT --call OP [--input JSON] [--json]` | Check an approved local Door operation and roll back the transaction. |
| `pdd jit status [PROMPT] [--json]` | With PROMPT, show Code Space freshness and the saved diff path. Otherwise show the Client JIT thermometer for this repository: percent of prompt operations compiled, cached artifacts, invalidated artifacts and AI calls saved. Needs Node.js 22+. |
| `pdd jit compile [PROMPT] [--fresh] [--model M] [--effort E] [--strict-compiler] [--trust-workspace] [--operation OP] [--force] [--provider NAME] [--json]` | Generate project code now and verify in a private copy. --fresh starts from the prompt, --trust-workspace approves local Story commands. With Client JIT flags compile prompt operations (all, one PROMPT, or one --operation) into local Client JIT artifacts and keep only artifacts that pass the approved cases. --force recompiles cached artifacts; --provider picks the compiler agent (codex, claude, pdd-codex or pdd-claude); --model and --effort pin invocation-scoped compiler settings; --strict-compiler rejects unverified or mismatched compilers. Needs Node.js 22+. |
| `pdd jit apply PROMPT --review-id ID [--json]` | Accept the exact verified patch identified by ID after rechecking the live workspace. |
| `pdd jit invalidate [PROMPT] [--all] [--json]` | Drop the cached Client JIT artifacts of one PROMPT, or of every prompt with --all (name exactly one). Needs Node.js 22+. |
| `pdd completion bash\|zsh` | Print local shell completion. |
| `pdd` | Launch root pdd.json "entry" when configured, or show local commands. |
| `pdd --help` | Show local commands. |
| `pdd -h` | Show local commands. |
| `pdd help` | Show local commands. |
| `pdd help prompting` | Show how to write prompts, Stories and tests, and where the guide is. |
| `pdd help all` | Show all commands, including advanced tools and compatibility options. |
| `pdd --version` | Show CLI version. |
| `pdd -VV [--verbose] [--json]` | Show CLI version, Prompt Interpreter build SHA (8 chars by default, full 40 chars with --verbose or --json), and supported formats; unknown when unavailable. Uses existing gh sign-in, with no AI call. |
<!-- END GENERATED: cli-commands:other -->

To turn on tab completion, add `source <(pdd completion zsh)` to `~/.zshrc` (after `compinit`), or `source <(pdd completion bash)` to `~/.bashrc`.

More detail: [Version details](cli-internals.md#version-details), [Formal-to-vector export](cli-internals.md#formal-to-vector-export).

### Client JIT (opt-in)

Client JIT compiles prompt operations into small local artifacts. A Check can then run them on your machine instead of on the interpreter, so it uses fewer AI calls. Each artifact must pass your approved cases before pdd keeps it.

- Native Rust commands (`pdd lint`, `pdd draw`, `pdd status`, `pdd prove`, `pdd doctor`, `pdd setup`, `pdd accounts`, `pdd billing`, and native `pdd_*` tools in `pdd mcp`) run without Node. Hosted Prompt Interpreter, live preview, `try_*` tools in `pdd mcp`, and Client JIT commands (`pdd jit status|compile|invalidate`, `pdd test --jit`) require Node.js >= 22.16.0.
- `pdd test --jit` runs steps that have a validated local artifact on your machine. Other steps run on the PDD interpreter with your gh login, and the interpreter's compile hints build new local artifacts.
- `pdd test --jit --offline` runs only local artifacts and makes no network call. `--offline` works only with `--jit`.
- Plain `pdd test` uses approved ready local code offline when available and runs on the Prompt Interpreter otherwise; `pdd test --no-jit` and `pdd test --interpreter-only` always force the ordinary Prompt Interpreter Check.
- Without Node.js >= 22.16.0, Client JIT commands stop with exit code 2 and this line: `Client JIT requires Node.js >= 22.16.0 (offline Rust commands such as lint, draw, status, and prove run without Node).`
- The npm package ships the Client JIT host in `runtime-jit/`. To use another copy, set `PDD_JIT_BRIDGE_PATH` to its `bridge.mjs`. pdd never runs a `runtime-jit/` folder from the repository you are in.
- The host gets `--root` (the Git root), `PDD_STATE_DIR`, `PDD_JIT_ROOT` and `PDD_JIT_WORKSPACE`. Every run except `pdd test --jit --offline` also gets `PDD_RUNTIME_URL`. Only `pdd test --jit` without `--offline` gets your token, as `PDD_RUNTIME_TOKEN`. The host's exit code becomes the exit code of pdd. pdd removes secrets from its output.

## Advanced

Most people do not need these commands. Open a group to see its table.

<details>
<summary><b>Cloud accounts:</b> <code>pdd accounts</code>, <code>pdd codex</code>, <code>pdd claude</code>, <code>pdd agy</code></summary>

`pdd accounts` manages Codex, Claude, and Antigravity logins in PDD Cloud. Your own `~/.codex/auth.json`, `~/.claude`, and Antigravity settings stay untouched. PDD Cloud may use the saved usage resets of Codex accounts by itself, because a reset that nobody uses is lost at its end date. The reset mode of an account is `auto` until its owner changes it. To turn this off for all your Codex accounts, run `pdd accounts policy --all --reset-credits manual`. The owner can also use a saved reset at any time with `pdd accounts reset LABEL`.

<!-- BEGIN GENERATED: cli-commands:accounts -->
| Command | What it does |
|---|---|
| `pdd codex [ARGS...]` | Launch codex through PDD Cloud. |
| `pdd claude [ARGS...]` | Launch claude through PDD Cloud. |
| `pdd agy [ARGS...]` | Launch agy through PDD Cloud. |
| `pdd agy --account LABEL [AGY_ARGS...]` | Launch agy pinned to an enrolled agy account. Put --account before Antigravity flags such as --conversation. |
| `pdd accounts [--fresh] [--provider codex\|claude\|agy] [--active] [--json]` | Show unified Cloud pool summary, warnings, and sorted seats (use --fresh or --verify for a live check). |
| `pdd accounts LABEL [--fresh] [--provider codex\|claude\|agy] [--json]` | Inspect one Cloud seat in detail (add --fresh for a live check). |
| `pdd accounts list [--fresh] [--verify] [--provider codex\|claude\|agy] [--active] [--json]` | Alias for pdd accounts. Use --fresh (or --verify) for a live quota and sign-in check. |
| `pdd accounts info LABEL [--fresh] [--provider codex\|claude\|agy] [--json]` | Show account metadata, quota, and owner sign-in email (use when LABEL matches a subcommand name). |
| `pdd accounts show LABEL [--fresh] [--provider codex\|claude\|agy] [--json]` | Quiet alias for pdd accounts info LABEL. |
| `pdd accounts status [--json]` | Show Cloud account enrollment, isolated Codex home, active leases, and token refresh/expiry health. |
| `pdd accounts whoami [--provider codex\|claude\|agy] [--json]` | Show currently active PDD Cloud seat(s) on this machine and current pane offline. |
| `pdd accounts current [--provider codex\|claude\|agy] [--json]` | Alias for pdd accounts whoami. |
| `pdd accounts why [--provider codex\|claude\|agy] [--json]` | Explain how PDD ranks accounts for rotation, including badges, optional scores, funding mode, and reset policy. |
| `pdd accounts add [--provider codex\|claude\|agy] [--label NAME] [--loop] [--replace] [--device-auth] [--no-interpreter] [--with USER\|ORG/TEAM[,...]]` | Sign in inside an isolated folder and upload the credential bundle to PDD Cloud (Codex enables Prompt Interpreter by default unless --no-interpreter is passed). Run pdd agy or pdd agy --account LABEL [AGY_ARGS...] to use an enrolled agy account. |
| `pdd accounts import [--provider codex\|claude\|agy] [--from PATH] [--label NAME] [--replace] [--no-interpreter] [--with USER\|ORG/TEAM[,...]]` | Import a Codex, Claude, or agy login into PDD Cloud (Codex enables Prompt Interpreter by default unless --no-interpreter is passed). Run pdd agy or pdd agy --account LABEL [AGY_ARGS...] to use an enrolled agy account. |
| `pdd accounts use LABEL [--provider codex\|claude\|agy] [--pin]` | Prefer LABEL in PDD's isolated Codex/Claude home (auto-rotating if it cools) or set the default agy seat; pass --pin (or select a cooling seat) to hard-pin it. For one-off agy pinning, run pdd agy --account LABEL [AGY_ARGS...] with --account before Antigravity flags such as --conversation. |
| `pdd accounts next [--provider codex\|claude\|agy]` | Skip the active seat and switch to the next ready account sorted by soonest weekly reset. |
| `pdd accounts policy LABEL [--provider codex\|claude\|agy] [--extra-credits on\|off] [--shared-extra-credits on\|off] [--reset-credits auto\|expiring\|manual] [--free-credits-until WHEN] [--json]` | View or update extra-credits and reset-credits policy for LABEL. |
| `pdd accounts policy --all --reset-credits auto\|expiring\|manual [--json]` | Set the saved-reset mode once for every Codex account that you own. |
| `pdd accounts reset LABEL [--provider codex\|claude] [--credit-id ID] [--reset-type general\|fable_opus\|fable\|opus] [--dry-run] [--yes] [--json]` | Inspect (--dry-run) or spend a Codex or Claude usage-limit reset credit for LABEL (works on cooling seats). |
| `pdd accounts pause LABEL [--provider codex\|claude\|agy]` | Pause automatic leasing for LABEL. |
| `pdd accounts unpause LABEL [--provider codex\|claude\|agy]` | Resume automatic leasing for LABEL. |
| `pdd accounts interpreter on\|off LABEL [--provider codex] [--json]` | Enable or disable Prompt Interpreter use of a Codex account (owner or authorized org admin). |
| `pdd accounts share LABEL [--provider codex\|claude\|agy] --with USER\|ORG/TEAM[,...]` | Share LABEL with GitHub users, organization teams, or @ORG targets without exposing raw credentials. |
| `pdd accounts share --all [--provider codex\|claude\|agy] --with USER\|ORG/TEAM[,...]` | Share all owned Cloud accounts (optionally filtered by provider) with GitHub users, organization teams, or @ORG targets. |
| `pdd accounts accept INVITE` | Accept a pending Cloud account share invite. |
| `pdd accounts unshare LABEL [--provider codex\|claude\|agy] --user USER` | Revoke shared access to LABEL for USER. |
| `pdd accounts unshare [LABEL] [--all] [--provider codex\|claude\|agy] [--user USER] [--with USER\|ORG/TEAM[,...]]` | Revoke shared access for users, organization teams, or @ORG targets across LABEL or all owned accounts. |
| `pdd accounts leave LABEL [--provider codex\|claude\|agy]` | Leave a shared Cloud account (direct or org/team share) without affecting the owner. |
| `pdd accounts remove LABEL [--provider codex\|claude\|agy]` | Delete an owned seat from PDD Cloud and revoke active leases (use leave for shared seats). |
| `pdd accounts log LABEL [--provider codex\|claude\|agy] [--json]` | Show the lease and sharing audit log for LABEL. |
| `pdd billing [--json]` | Show PDD Cloud credit wallet balances, spend rate, auto-reload status, and shared seat reserves. |
| `pdd billing status [--json]` | Show PDD Cloud credit wallet balances, spend rate, auto-reload status, and shared seat reserves. |
| `pdd billing history [--limit N] [--raw] [--json]` | Show recent grouped PDD Cloud billing activity or raw ledger entries (limit 1..200). |
| `pdd billing packs [--json]` | List published PDD Cloud credit packs and custom top-up limits. |
| `pdd billing claim-starter [--json]` | Claim your one-time eligible PDD Cloud starter credit grant. |
| `pdd billing buy <PACK \| --usd N \| --credits N> [--country CC --state ST --zip ZIP] [--no-open] [--wait] [--json]` | Create a human-gated Stripe Checkout link with CA SB 122 tax quote for a credit pack or custom top-up; validates https://checkout.stripe.com/ and optionally waits for settlement. |
| `pdd billing receipt <PAYMENT_REF> [--json]` | Show an owner-scoped private payment and tax receipt by payment reference. |
| `pdd billing auto-reload [status] [--json]` | Show saved card (brand and last4 only) and auto-reload status. |
| `pdd billing auto-reload status [--json]` | Show saved card (brand and last4 only) and auto-reload status. |
| `pdd billing auto-reload setup [--threshold N] [--amount N] [--no-open] [--json]` | Create a $0 Stripe Setup Checkout link to save or replace a card without enabling auto-reload. |
| `pdd billing auto-reload set --on\|--off [--threshold N] [--amount N] [--max-gross USD] [--confirm-tax-consent] [--yes] [--json]` | Enable, update, or disable automatic reload with explicit max-gross cap and CA SB 122 tax consent confirmation (CLI-only). |
| `pdd billing auto-reload remove-card [--yes] [--json]` | Remove the saved auto-reload card and disable auto-reload after confirmation (CLI-only). |
| `pdd billing reserve <LABEL\|SEAT_ID> <PERCENT> [--json]` | Set the Share-to-Earn capacity reserve percentage (1..99, warns below 30%) for an owned shared seat (CLI-only). |
<!-- END GENERATED: cli-commands:accounts -->

`pdd accounts show LABEL` displays the owner's sign-in email when Cloud supplies it. The sign-in guidance includes that email when the account needs re-authentication. Owned accounts without a recorded email show `unavailable` until a successful sign-in supplies one. Cloud returns `provider_email: null` for borrowed accounts. The `show`, `list`, and `status` JSON forms include `provider_email` from Cloud.

Run `pdd codex resume`, `pdd claude`, or `pdd agy` to use a PDD Cloud account with your installed tool. Put `--account LABEL` or `--account=LABEL` first to pin a seat. Put `--pdd-help` first for wrapper help. Tool flags such as `--help` and `--version` go to the tool. Antigravity requires native PDD.

The hyphen forms `pdd-codex`, `pdd-claude`, and `pdd-agy` still work. Use `pdd codex logout` or `pdd claude logout` to end the shared Cloud lease.

For a foreground Claude invocation with `--output-format json`, the wrapper adds `pdd_effort.requested_effort` and `pdd_effort.source` to the JSON object when it can read the request from `--effort`, `CLAUDE_CODE_EFFORT_LEVEL`, or `effortLevel` in explicit `--settings`. The source is `flag`, `environment`, or `settings`. These fields record the requested effort only. Set `PDD_CLAUDE_PRESERVE_JSON=1` for byte-for-byte stock stdout.

More detail: [Cloud accounts](cli-internals.md#cloud-accounts), [Machine and account health](cli-internals.md#machine-and-account-health).

</details>

### Explain resource bindings

Run `pdd test --explain-bindings STORY` before a check. It shows which test data each step uses, and it makes no paid call. Exit 4 means that a binding is missing. Exit 0 means that the local plan is complete.

More detail: [Explain resource bindings](cli-internals.md#explain-resource-bindings).

## More detail

[CLI details](cli-internals.md) has the exact rules for agents and power users: limits, file formats, caches, waits and recovery steps.

To run pdd from a source checkout, see [Contributing](../CONTRIBUTING.md).
