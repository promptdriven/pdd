# Adaptive AI prompt and Story lint engine

Runs read-only, advisory AI review (`pdd lint --ai`) over prompts and Stories using adaptive checklists, architecture-graph facts, bounded inline linked-file excerpts, on-disk quote verification, an adaptive second-eyes verifier, and an out-of-repo cache.

Static rules catch broken links and missing anchors, but ambiguous requirements and cross-file contract gaps still slip past them. Inlining bounded linked evidence and checking every AI claim against real files on disk while keeping AI advice non-blocking gives reviewers trustworthy signal across both tool-enabled and strictly tool-less read-only providers without breaking offline checks or writing inside user repos.

**In short**
- Starts when a person runs `pdd lint --ai` on a repository, a Git diff, or selected paths.
- Limits: bare runs past 12 targets auto-scope to `--diff`, runs past 6 targets execute in deterministic batches of 6, verified quotes need at least 8 characters, `base -> head` prompt/contract diffs cap at 32 KiB total (8 KiB per file), terminal output caps at 7 items (all `high` up to 15), total wall-clock `--timeout` defaults to 5 minutes with 40% reserved for Pass 2, and caches prune past 30 days or 500 entries.
- When it says no: invalid flags or diff refs exit `2`, offline lint errors exit `1`, and AI warnings or an unavailable provider stay advisory with exit `0`.

![Inputs, outputs and dependencies of cli/ai-lint](../../.pdd/cards/cli/ai-lint.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `select_review_checklists` | `{ targets, manifest, graph_facts, security_delta? }` | `{ checklists: text[] }` | — | — |
| `verify_candidate_findings` | `{ findings, root: text }` | `{ verified: LintFinding[], dropped: int }` | — | `fs.read` |
| `should_run_second_eyes_verifier` | `{ verified_findings, verify_min_override? }` | `{ run_verifier: bool }` | — | — |
| `run_adaptive_ai_lint` | `{ cwd: text, targets: text[], diff_base?, provider?, mode?, json: bool, timeout_min? }` | `{ exit_code: int, ai_status, findings: LintFinding[], offline_result }` | `invalid_args`, `invalid_mode`, `invalid_diff_base` | `repo-hygiene-lint.run_offline_lint`, `arch-graph.derive_arch_graph`, `story-lint.is_lintable_story_path`, `agent-adapters.build_readonly_agent_args`, `agent-adapters.scrub_readonly_env`, `agent-adapters.extract_json_object`, `agent-config.load_agent_definitions`, `secret-redaction.redactSecrets`, `fs.read`, `fs.write` |

## External ports

- `fs.read`
- `fs.write`

## Dependencies

- [Architecture graph](arch-graph.prompt.md)
- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md)
- [Story structural lint](story-lint.prompt.md)
- [Read-only agent arguments and replies](agent-adapters.prompt.md)
- [Named local agents](agent-config.prompt.md)
- [Shared secret redaction](secret-redaction.prompt.md)
- [LintFinding](../../contracts/lint-and-prove.md#lintfinding)
- [ArchGraphSnapshot](../../contracts/lint-and-prove.md#archgraphsnapshot)

</details>

## One review with Eli

Eli edits `prompts/orders.prompt.md` and runs `pdd lint --ai`. Offline lint passes first, and `auto` provider selection picks his active `claude` session in read-only mode. Pass 1 inspects the prompt and its bounded inline linked contract and scenario excerpts with the `contracts` and `coverage` checklists and suggests two findings. Quote verification checks both quoted snippets against the files on disk, keeping both verified findings. Pass 2 reviews both candidates with their cited file excerpts, drops one false positive, and prints the remaining `high` finding followed by the summary line naming `claude` (`personal`) with exit `0`.

## Advisory exit codes, providers, and caching

**AI findings or an unavailable AI provider never cause a non-zero exit when offline checks pass.** Exit `1` happens when offline structural lint finds errors or exceeds the requested offline warning limit, and exit `2` happens on bad arguments, unknown mode or provider, invalid `--diff REF`, unmatched targets, or a non-Git folder. Valid modes are `adaptive` (default), `single`, and `single-verify`.

Provider resolution picks from `auto` (default), personal CLIs (`codex`, `claude`, `agy`, setting `PDD_CLOUD_STEP_ISOLATED=1` so Cloud pools never hijack personal logins), PDD Cloud pools (`pdd-codex`, `pdd-claude`, `pdd-agy`, invoking the PDD Cloud account wrapper `pdd <provider>` / `pdd-<provider>` with `provider_mode: "cloud"` and reporting `unavailable` visibly if unenrolled or if the underlying CLI binary is missing), and custom `~/.config/pdd/agents.json` entries. In `auto` mode, read this precedence from top to bottom:

1. Explicit `--provider` (or `--agent`) flag.
2. `PDD_AI_LINT_PROVIDER`, then `PDD_LINT_AGENT`.
3. Active host session affinity (`HERDR_PDD_WRAPPER` for enrolled `codex`/`claude` Cloud pools; `CLAUDECODE`/`CLAUDE_CODE_*` or `CODEX_THREAD_ID`/`CODEX_SANDBOX*` preferring personal mode when personal auth exists or the provider is unenrolled, and falling back to the enrolled Cloud pool when personal auth is absent).
4. Installed personal CLI with local personal auth (`codex`, `claude`), then enrolled PDD Cloud pool (`pdd-codex`, `pdd-claude` — never `agy` or `pdd-agy` in `auto`), then installed CLI (`codex`, `claude`) in `personal` mode.
5. Friendly `unavailable` advisory with exit `0`.

Select `agy` or `pdd-agy` explicitly; `auto` never selects Antigravity. Both `--provider agy` and `--agent agy` run one non-interactive, read-only review per request with MCP disabled.

Reviewers run in the real repository root with read-only settings (`Read`, `Glob`, `Grep` for Claude; `--sandbox read-only` with shell/code-mode features disabled for Codex; `--mode plan --sandbox` for Antigravity) and scrubbed child environments, unwrapping provider envelopes cleanly. When invoking an enrolled PDD Cloud wrapper (`pdd codex`, `pdd claude`, `pdd agy`), the wrapper authenticates to PDD Cloud and strips all `PDD_*` environment variables before spawning the underlying agent binary. Cache files live strictly outside user repos in the first available folder of `PDD_CACHE_DIR/lint`, `XDG_CACHE_HOME/pdd/lint`, `PDD_STATE_DIR/cache/lint`, or `~/.cache/pdd/lint` (`0700` dir, `0600` files, pruned past 30 days or 500 entries, keyed on the rendered Pass-1 inputs including any `base -> head` security-delta hash, provider, mode, model, and linked file hashes). Hidden host-plumbing modes (`--ai-emit-pack`, `--ai-emit-verify`, `--ai-apply`) remain supported.

For example: Eli runs `pdd lint --ai` inside a personal Claude Code session (`CLAUDECODE` set with personal Claude login) with no flag; step 3 wins over enrolled Cloud pools, so `claude` runs in `personal` read-only mode. On a headless VM enrolled in PDD Cloud Accounts with no personal `~/.codex/auth.json` or `~/.claude/.credentials.json`, step 4 picks `pdd-codex` in `cloud` mode automatically.

## Checklists, verification, and running review

### `select_review_checklists`

Chooses which review checklists run for the selected targets, linked manifest, and `graph_facts`.

**The `contracts` checklist always runs, and extra checklists turn on only when matching files or risks are present (3 streamlined checklists total; style-only `design` is dropped).**

- `contracts`: always runs; covers internal soundness, cross-file interfaces, `native-only` adapters, and `product/plan.md ## Boundaries` / architecture alignment.
- `coverage`: added when Stories, scenarios, product docs, or tests exist (noting inline tests such as Rust `#[cfg(test)]`).
- `security`: added for `native-only` prompts, modules touching auth, trust, money, or security, or a `base -> head` security delta touching auth, trust, socket, IPC, receipt, or security terms. Includes prompt-amendment security laundering (`base -> head`), confused-deputy / IPC privilege separation, and fail-open scanner checks.

The review also asks the questions that offline lint cannot prove:

| Checklist | Question |
|---|---|
| `contracts` | Is one name used for two kinds of service? |
| `contracts` | Does the text name an owned file that does not exist? |
| `coverage` | Does a test load sample data that it seems to need but never uses? |
| `coverage` | Does a test expect a change that nothing in it can make? |
| `coverage` | Does a test use a control that the screen prompt does not describe? |
| `coverage` | Does a simulated service get an input name that its prompt does not know? |
| `coverage` | Is there a screen that a person cannot reach or leave? |
| `coverage` | Is the first screen tested only with prepared data, and never empty? |

Data from a shared sample file is not a problem because one test uses only a part of it.

For example: a prompt linking `contracts/accounts.md` with paired Stories gets `contracts`, `coverage`, and `security`.

### `verify_candidate_findings`

Checks every candidate finding's quoted text against the real files under `root` and returns `{ verified, dropped }`.

**Any candidate whose quote cannot be verified on disk is dropped before reaching the person.**

Quote matching normalizes Unicode NFC, smart quotes, whitespace, and copied line numbers. A quote must be at least 8 characters long (or match an entire line when shorter than 8), and ellipsis splits require at least 12 characters per part. Canonical checklist categories are `contracts`, `coverage`, and `security`; legacy aliases map cleanly (`contract`, `interfaces`, `architecture` → `contracts`; `trace` → `coverage`; `abuse` → `security`), and unknown categories default to `contracts`. Cross-file findings (carrying `cross_file` or `cross_file_quote`) need verified quotes in both files (except findings anchored on `architecture.md`, where the second quote is optional).

For example: a candidate cites a 6-character fragment inside a 40-character line; because it is shorter than 8 characters and not a full-line match, it is dropped and `dropped` increases by 1.

### `should_run_second_eyes_verifier`

Decides whether Pass 2 runs over the verified findings, honoring any explicit `verify_min_override`.

**Pass 2 skips when there are zero verified findings or a single clear `high` finding, and runs on two or more findings or any lone `medium` or `low` finding.**

For example: Pass 1 produces one verified `medium` finding; Pass 2 runs to confirm whether it is worth reporting.

### `run_adaptive_ai_lint`

Coordinates offline lint, target scoping, architecture-graph context, Pass 1, quote verification, adaptive Pass 2, caching, and output formatting.

**Offline lint always runs first, and nothing is ever written inside the user's repository.**

Bare `pdd lint --ai` with more than 12 targets auto-scopes to `--diff` (when inside a Git repo) and prints a one-line note pointing to `pdd lint --ai .`; when zero targets changed, it finishes cleanly with zero findings and zero AI calls. Explicit directories (such as `.` or `prompts/server`) expand to their primary targets. Any run with more than 6 targets executes in deterministic path-sorted batches of 6 targets, using per-batch cache keys and merging verified findings and funnel statistics cleanly across batches.

Pass 1 uses the canonical `contracts|coverage|security` checklist schema and inlines bounded, secret-redacted linked-file excerpts with exact 1-based original line numbers (prioritizing anchored sections of linked contracts, paired scenarios, paired Stories, peer prompts, and architecture docs) so strictly tool-less read-only providers such as Codex see linked evidence with zero shell execution. When `--diff` (or `--base`) is active and any target prompt or linked contract changed relative to the resolved base commit, Pass 1 includes a bounded, secret-redacted `base -> head` unified diff section (`=== BASE -> HEAD PROMPT/CONTRACT SECURITY DELTA ===`, up to 8 KiB per file and 32 KiB total) instructing the reviewer never to treat modified `HEAD` prompt or contract edits as trusted security authority and to flag weakened authentication, broadened trust boundaries, or synthetic delivery/verification receipt fallbacks; when no prompt or linked contract changed, the section is omitted.

Graph context comes directly from `derive_arch_graph` (`architecture_docs`, `boundaries`, `world_writers`, up to 60 entries per summary list). `graph_facts.cycles` excludes cycles composed solely of navigation UI screen prompts (matching offline lint), while keeping non-screen and mixed cycles.

Pass 2 inlines bounded, exact-line-numbered excerpts for every file and cross-file cited by the verified candidates plus relevant paired context so tool-less providers can verify or disprove candidates without shell tools. `--timeout MIN` enforces a total wall-clock budget across passes and batches (default 5 minutes, reserving 40% of the batch budget for Pass 2 when Pass 2 is enabled). Terminal output shows all `high` findings (up to 15), fills up to 7 total slots with `medium` and `low`, and always prints the summary line naming the resolved provider, billing mode (`personal` or `cloud`), and cache status even when findings are present; `--json` returns the canonical `pdd.ai-lint.v2` payload with `cap7_dropped`. On a provider failure or timeout, `ai_warning` and the summary line emit only the last sanitized, bounded, secret-redacted stderr/error line — never raw echoed prompts or multi-line dumps.

For example: a repository has 20 prompts and Eli runs bare `pdd lint --ai` with 2 prompts changed; it auto-scopes to those 2 changed targets and notes `pdd lint --ai .` for a full scan.

It says no when:

- flags, provider name, target path, or non-Git folder are invalid → `invalid_args`
- `--mode` is not `adaptive`, `single`, or `single-verify` → `invalid_mode`
- `--diff` names an invalid or missing Git ref → `invalid_diff_base`
