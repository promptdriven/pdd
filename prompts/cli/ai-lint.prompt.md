# Adaptive AI prompt and Story lint engine

Own `src/cli/ai-lint-engine.mjs` and `src/shared/provider-resolve.mjs`. Export `AI_LINT_MODES`, `REVIEW_CHECKLISTS`, `MAX_AI_LINT_FINDINGS`, `loadBaseTrustedReviewScope`, `collectLinkedManifest`, `selectReviewChecklists`, `normalizeQuoteText`, `verifyQuoteOnDisk`, `verifyCandidateFindings`, `shouldRunSecondEyesVerifier`, `buildAdaptiveLintPrompt`, `buildVerifierPrompt`, `applyVerifierDecisions`, `rankAndCapFindings`, `resolveAiLintCacheDir`, `computeAiLintCacheKey`, and `runAdaptiveAiLint(options, ports)`.

Run **recommended**, adaptive, advisory-only AI prompt and Story lint for `pdd lint --ai` and its hidden host-plumbing modes (`--ai-emit-pack`, `--ai-emit-verify`, `--ai-apply`) with zero `runtime-seam` imports and zero writes inside user repositories.

## Domain decisions

### Modes, provider resolution, and advisory exit contract

- `pdd lint --ai` is **recommended** for stronger prompts and Stories while staying strictly advisory: AI findings and unavailable/incomplete AI reviews NEVER cause a non-zero exit code when offline structural checks pass (exit `0`; exit `1` ONLY on offline structural errors; exit `2` on invalid usage, invalid mode/provider, non-Git repo, bad explicit `--diff REF`, unmatched target, or unreadable plumbing input).
- Read `mode` from `options.mode` or `env.PDD_AI_LINT_MODE` (default `"adaptive"`). Valid values: `"adaptive"`, `"single"`, `"single-verify"`. Any other non-empty value refuses with exit `2`.
- **Unified provider/account resolution (`src/shared/provider-resolve.mjs`):**
  - Accept `--provider` (and `--agent` alias) with values:
    - `auto` *(default when omitted)*: deterministic auto-detection (0 network calls, < 5ms).
    - `codex`, `claude`, `gemini`: **personal** CLI login (`mode: "personal"`, sets `PDD_CLOUD_STEP_ISOLATED=1` so PDD Cloud accounts NEVER hijack personal logins).
    - `pdd-codex`, `pdd-claude`: **PDD Cloud pool** (`mode: "cloud"`, routes through `step-runner.mjs` Cloud lease; requires an enrolled PDD Cloud account for that provider and fails visibly as `unavailable` if none is enrolled, never silently burning personal quota).
    - `<ENTRY>`: any named custom agent entry from `~/.config/pdd/agents.json` (`loadAgentDefinitions`), running in `personal` mode with its configured `{ kind, command, env }`.
  - **Auto-detect precedence** when explicit `--provider`/`--agent` is unset or `auto`:
    1. Explicit `--provider` / `--agent` flag (if not `auto`).
    2. Environment default `PDD_AI_LINT_PROVIDER` or `PDD_LINT_AGENT` (if set and not `auto`).
    3. Active host session affinity (when base CLI binary is on `PATH`):
       - Inside Claude Code (`CLAUDECODE` / `CLAUDE_CODE_*`): `pdd-claude` if enrolled in PDD Cloud, else `claude`.
       - Inside Codex (`CODEX_THREAD_ID` / `CODEX_SANDBOX*`): `pdd-codex` if enrolled in PDD Cloud, else `codex`.
       - Inside Gemini CLI (`GEMINI_CLI_SESSION*`): `gemini`.
    4. Enrolled PDD Cloud pool (when base binary is on `PATH`): `pdd-codex` -> `pdd-claude`.
    5. First installed personal CLI on `PATH`: `codex` -> `claude` -> `gemini`.
    6. None installed: never crash with `spawn codex ENOENT`. Emit a clear friendly `unavailable` warning (`ai_status: "unavailable"`) while keeping exit `0` when offline checks pass.
- **Env scrubbing and lease-vs-child split (`src/shared/readonly-agent.mjs` & `src/accounts/step-runner.mjs`):**
  - Personal mode (`cloudMode: false`) retains ONLY the chosen personal tool's own API/auth env vars (`OPENAI_API_KEY`, `CODEX_API_KEY`, `OPENAI_BASE_URL` for `codex`; `ANTHROPIC_API_KEY`, `ANTHROPIC_AUTH_TOKEN`, `ANTHROPIC_BASE_URL`, `CLAUDE_CODE_USE_*`, `AWS_*`, `GOOGLE_APPLICATION_CREDENTIALS` for `claude`; `GEMINI_API_KEY`, `GOOGLE_API_KEY` for `gemini`) while stripping cross-vendor keys, `GH_*`, and session markers (`CLAUDECODE`, `CLAUDE_PID`, `CODEX_THREAD_ID`, etc.) and redacting all secret values in output.
  - PDD Cloud mode (`cloudMode: true`) passes full raw `env` (including `GH_TOKEN`/`GH_CONFIG_DIR`) ONLY to the Node-side PDD Cloud lease call (`leaseEnv`) while passing strictly scrubbed child env (zero `GH_*`, zero personal API keys) to the spawned child process.
- **Transparent summary & last-line stderr reporting:** Print the resolved provider and billing mode (`personal` vs `cloud`) in the summary line (e.g., `AI lint (adaptive, claude [personal]): ...` or `AI lint (adaptive, pdd-codex [cloud]): ...`). On provider failure, report the **last** non-empty sanitized stderr line (not CLI version banners like `OpenAI Codex v0.159.1`).

### Unified offline core, scoping, auto-scoping, and batching

- Call `runOfflineLintCore()` from `src/core/lint/run-local-lint.mjs` so `pdd lint --ai` and `pdd lint --ai --diff` run the EXACT same offline checks (including coded `.ui.svg`, `compact-scenario-compile`, `invalid-json`, `file-not-utf8`, `conflict-marker`, and `--diff` `-z` diff / `diff-focus-only` checks) and share `resolveLintScope` — fixing non-ASCII filenames like `prompts/café.prompt.md` under `--diff`.
- When bare `pdd lint --ai` (no explicit targets, no `--diff`) resolves more than `12` primary targets, auto-scope to `--diff` (with a clear 1-line note explaining `pdd lint --ai .` reviews all targets in batches). When explicit `.` (or a folder) resolves more than `6` targets, process targets in deterministic batches of `6` (grouping paired Stories with their prompts) and merge findings through the shared Step 4/5/6 pipeline.
- Validate explicit `--diff REF` / `--base REF` fail-closed (exit `2` on unresolvable explicit ref or invalid leading `-`/control chars). Load optional `review.scope` from `pdd.json` (merge-base when available, else working tree).

### Unbounded linked-file manifest and compact graph facts

- Build an unbounded linked-file manifest (`outgoing_links`, `incoming_links`, `contracts`, `paired_stories`, `paired_scenarios`, `paired_tests`, `svg_drawings`, `owned_code`, `all_linked`) and compact `graph_facts` (`declared_links`, `cycles`, `layering_violations`, `native_only_targets`).
- **Native engine reads the architecture graph.** The native (Rust) `collect_linked_manifest` builds the graph once with `derive_arch_graph` (see [Architecture graph](arch-graph.prompt.md)) and reads the manifest and graph facts from it, so `pdd lint --ai` sees the same links as `pdd lint --graph`. `declared_links` lists each target prompt's `## Dependencies` prompts and contracts, plus `anchors` (`contracts/world.md#ledger`). Graph facts also carry `boundaries`: the `product/plan.md` boundaries whose `from` or `to` list names a target's part. Empty lists are left out. The JS engine is frozen and keeps its own collector.
- **Architecture docs and summary (native).** `product/architecture.md` and each `<part folder>/architecture.md` that exists are architecture docs: free-form text for people, never parsed. They are product documents. Bare `pdd lint --ai` reviews them as targets. When one is not a target, it is in `manifest.all_linked`, so an edit changes the cache key. `graph_facts.architecture_docs` lists them. When `product/plan.md ## Boundaries` has rows or an architecture doc exists, `graph_facts.architecture` holds a short, sorted summary of the graph: `parts` (`id`, `folder`), `cross_part_links` (`depends_prompt` edges between two different parts, as `from_part`, `to_part`, `from`, `to`), `part_contracts` (each part with the sorted `path` or `path#anchor` contract links of its prompts), all `boundaries` and `world_writers`. Each list keeps at most `60` entries; a `truncated` map counts the rest.
- Each architecture summary boundary includes `contracts`, the full ordered list of resolved paths. A row with only the legacy `contract` path has a one-element list, and a row without a resolved path has an empty list. The existing nullable `contract` field still reports the first resolved path.
- **Native reviewer process.** The reviewer runs in the real repository root with read-only tools (`Read`, `Glob`, `Grep` for Claude; Codex `--sandbox read-only`; Gemini plan mode), never in an empty folder with tools off. A temporary folder holds only the provider's output file. The answer is the JSON object that holds `findings` (Pass 1) or `decisions` (Pass 2); provider envelopes such as Claude's `{"result": "<json text>"}` are unwrapped until that key appears, and an envelope without it is not an answer.
- **Native `--diff`.** `--diff` keeps the resolved mode (`adaptive` by default). Without explicit targets, the targets are only the changed or untracked Git-visible prompts, Stories, app maps and architecture docs; an added file is `is_new`. The other changed visible files are `changed_support_files` for checklist routing.
- **Polyglot classification:** Remove narrow `CODE_EXT_RE` and hardcoded top-level folder regexes. Classify owned code via `promptsByCode` (`Prompt:` headers / `pdd-bindings.json`), extract mentioned repo paths against `allowedSet` directly (working for monorepos like `packages/`, `crates/`, `services/`, `cmd/`), and discover paired tests without a narrow language extension list.

### Adaptive checklist routing (`skills/pdd/references/review/*.md`)

- `contract`: always active.
- `interfaces`: active when any target is a contract, `.ui.svg`, app-map, or owned code file, or has outgoing/incoming links, contracts, or `kind: native-only` target/neighbor.
- `trace`: active when any target is a Story, scenario, product doc, or test, or paired/changed Stories/scenarios/tests/product docs exist (`skills/pdd/references/review/trace.md` instructs reviewers to inspect inline tests such as Rust `#[cfg(test)]`, Zig `test`, and doctests inside owned code before reporting a missing test).
- `abuse`: active when any target is `kind: native-only` or touches auth/trust/money/pricing/security.
- `design`: active when at least one target `.prompt.md` is brand-new (`isNew`) or huge (`> 350` lines).
- `architecture` (native, built in, at most `400` words): active when `product/plan.md ## Boundaries` has rows or an architecture doc exists. It compares `graph_facts.architecture` with the `## Boundaries` table and the architecture docs. It reports cross-part links that no row allows or that a design rule forbids, a row whose contract only one side links, client-dialer vs. server-listener transport that cannot work (a phone or device that dials out over `adb reverse` or NAT while the other side expects to dial it), producer and consumer that disagree on socket, HTTP or SSE shape, and change history kept inside contracts. A finding quotes the primary file verbatim; `cross_file` and `cross_file_quote` are optional, so a missing link or an unmodeled prompt is never dropped for lack of a second quote.

### Step 4 deterministic verification, Step 5 Adaptive Gate, Step 6 tiered cap & out-of-repo cache

1. **Step 4 (`verifyQuoteOnDisk` & `verifyCandidateFindings`):**
   - Normalize quotes and disk lines with `.normalize('NFC')`, smart-quote folding, zero-width stripping, and whitespace collapsing.
   - Strip accidental copied `^\d+:\s` line-number prefixes when retrying a quote match.
   - Require `normQuote.length >= 8` for substring matching; quotes shorter than `8` characters must match a full normalized line (`normLine === normQuote`).
   - Support ellipsis splits (`…` or `...`): when split parts each have `>= 12` characters and appear in order within the search window/file, accept the match.
   - Enforce `interfaces` / cross-file distinct-file dual-quote verification (`cross_file !== file`) AND enforce `abuse` `test_idea` deterministically in Step 4 (drop any `abuse` finding lacking a non-empty `test_idea` before Step 5).
2. **Step 5 (Adaptive Second-Eyes Gate, slim verifier prompt, 5-min budget):**
   - Default to the **Adaptive Gate** (`shouldRunSecondEyesVerifier`):
     - `0` verified findings -> skip Pass 2.
     - `>= 2` verified findings -> run Pass 2.
     - `1` verified finding -> skip Pass 2 ONLY if `severity === 'high'` AND `checklist !== 'design'`; run Pass 2 for any single `medium`, `low`, or `design` finding.
     - Honor explicit numeric `PDD_AI_LINT_VERIFY_MIN=N` override when set (`verified.length >= N`).
   - Slim Pass-2 prompt (`buildVerifierPrompt`): include the verified candidate findings and the target + linked file path list only — do NOT dump full target file contents into Pass 2 (the verifier reads files on disk via `Read`, `Glob`, `Grep`).
   - Default total timeout is `5` minutes (`300_000` ms) with `40%` reserved for Pass 2 (Pass 1 receives `60%` of the budget so Pass 2 is not starved).
3. **Step 6 (Severity-tiered cap & external cache outside user repos):**
   - Keep default terminal cap `7` (`MAX_AI_LINT_FINDINGS = 7`, overridable via `PDD_AI_LINT_MAX_FINDINGS`), **never hiding `high` findings**: terminal output displays all `high` findings (up to `15`), filling remaining slots up to `7` with `medium`/`low`. `--json` includes ALL verified findings (`findings`), recording `cap7_dropped` for terminal truncation metadata.
   - **Cache strictly outside user repositories** (ZERO writes inside user repos; delete `seedPddGitignore`):
     - Directory precedence (`resolveAiLintCacheDir(env)`): `env.PDD_CACHE_DIR/lint` > `env.XDG_CACHE_HOME/pdd/lint` > explicit `env.PDD_STATE_DIR/cache/lint` > `~/.cache/pdd/lint`.
     - Create directories with mode `0700` and cache files with mode `0600` (atomic temp+rename). On write, prune entries older than `30` days and keep at most `500` newest files.
     - Hash the rendered Pass-1 prompt text alongside provider, mode, model, verify gate config, and linked-file hashes inside `computeAiLintCacheKey` so PDD prompt/instruction upgrades automatically invalidate stale caches.

### Hidden host-plumbing modes

- `--ai-emit-pack`, `--ai-emit-verify PATH`, and `--ai-apply PATH` remain supported for `/pdd` native subagents, sharing the same Step 4/5/6 verification, adaptive gate, tiered cap, and external cache.

## Dependencies

- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md): `runOfflineLintCore`, `resolveLintScope`, `extractDependencyLinkTargets`, `isNativeOnlyPrompt`, `countFileLines`, `scanMarkdownLinesAndFences`, `compileGlobMatcher`, `scenarioPromptRefs`, `isContractDocPath`, `isCustomRuleTestFile`.
- [Story structural lint](story-lint.prompt.md): `isLintableStoryPath`.
- [Agent adapters](agent-adapters.prompt.md): `runStepAgentProcess`.
- [Agent config](agent-config.prompt.md): `loadAgentDefinitions`.
- [Secret redaction](secret-redaction.prompt.md): `knownSecretValues`, `redactSecrets`.

- Recognize `agy` in Cloud enrollment metadata. Preserve the existing lint provider choices and automatic selection order.
