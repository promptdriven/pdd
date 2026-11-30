# Adaptive AI prompt and Story lint engine

Run adaptive, advisory-only AI prompt and Story lint for `pdd lint --ai` and hidden host-plumbing modes (`--ai-emit-pack`, `--ai-emit-verify`, `--ai-apply`) with zero `runtime-seam` imports. Combine offline Tier-0 lint, unbounded linked context, read-only model review, on-disk quote verification, second-eyes verification, and SHA-256 caching.

## Dependencies

- [Repo hygiene and offline PDD lint](repo-hygiene-lint.prompt.md): `lintRepoProject`, `extractDependencyLinkTargets`, `isNativeOnlyPrompt`, `countFileLines`, `scanMarkdownLinesAndFences`, `compileGlobMatcher`, `scenarioPromptRefs`, `isContractDocPath`, `isCustomRuleTestFile`, `resolveDefaultBaseRef`.
- [Story quality lint](story-lint.prompt.md): `isLintableStoryPath`.
- [Agent adapters](agent-adapters.prompt.md): `runStepAgentProcess`.
- [Secret redaction](secret-redaction.prompt.md): `knownSecretValues`, `redactSecrets`.

## Domain decisions

### Modes, providers, and exit policy

| Setting | Source | Default | Validation |
|---|---|---|---|
| `mode` | `options.mode` / `env.PDD_AI_LINT_MODE` | `"adaptive"` | `AI_LINT_MODES`: `"adaptive"`, `"single"`, `"single-verify"`; other non-empty exits `2` |
| `provider` | `options.provider` / `env.PDD_AI_LINT_PROVIDER` | `"codex"` | `READONLY_PROVIDERS` (`codex`, `claude`, `gemini`); others (incl. `agy`) exit `2` |
| `model` | `options.model` / `env.PDD_AI_LINT_MODEL` | Optional | Passed through when set |
| `verifyMin` | `parsePositiveInt(env.PDD_AI_LINT_VERIFY_MIN, 2)` | `2` | Min quote-verified findings to run Pass 2 |
| Cache bypass | `PDD_AI_LINT_NO_CACHE=1` | Unset | Bypasses cache read and write |

- **Exit policy:** AI warnings never fail a run. Exit `1` only when offline Tier-0 structural lint reports errors on target scope; exit `2` on usage, non-Git, unmatched/unsafe target, invalid mode/provider, stale cache key, or unreadable plumbing input.

### Target selection and merge-base review scope

- **Safety:** require Git root (`git rev-parse --show-toplevel`, else exit `2`); enforce `workspace.policy({ root })`, canonical in-repo paths, non-secret paths (`isSecretPath` false), and regular non-symlink UTF-8 reads.
- **Base ref:** validate explicit `--diff REF` / `--base REF` fail-closed (reject leading `-` or control chars; resolve via `git rev-parse --verify --end-of-options <ref>^{commit}`, exit `2` if unresolvable; never fall back to working-tree `pdd.json` or `HEAD`). Pass `enforceBaseTrust: isDiff` and `trustBaseRef` to `lintRepoProject`.
- **Merge-base `review.scope`:** `loadBaseTrustedReviewScope` loads `git show <merge-base>:pdd.json` (working-tree fallback only if no base ref exists), accepting include globs or `{ include?: string[], exclude?: string[] }`. Feature-branch edits never override merge-base scope.

| Mode | Selection rule |
|---|---|
| Explicit `words` | Any existing regular non-symlink, non-secret repo/`cwd`-relative file (prompts, Stories, scenario `.json`, `app-map.json`/`app/maps/*.json`, `.ui.svg`, `product/*.md`, `contracts/*.md`, owned code via `// Prompt:` or `pdd-bindings.json`, or any repo file), plus dirs and Story stems. Keep all in `targets`; exit `2` only on `ENOENT` or workspace/symlink/secret violation. |
| `--diff [BASE]` / `--base REF` | Changed/untracked PDD targets (prompts, Stories, contracts, product docs, scenarios, app-maps, `.ui.svg`, owned code) vs merge-base; record other changed supporting files (e.g. native tests); mark added/untracked prompts `isNew: true`. |
| Default repo-wide | All non-fixture Git-visible `.prompt.md` and lintable Stories matching `review.scope`; mark prompts absent from merge-base or untracked `isNew: true`. |

### Unbounded linked-file manifest and graph facts

`collectLinkedManifest` scans all allowed repo files with **no neighbor cap**:

| Field | Contents |
|---|---|
| `outgoing_links` / `incoming_links` | Canonical relative Markdown links from targets / reverse links to targets |
| `contracts` / `svg_drawings` / `owned_code` | Linked `contracts/**` or contract docs / linked `.ui.svg` / owned code (`// Prompt:` or `pdd-bindings.json`) |
| `paired_stories`, `paired_scenarios`, `paired_tests` | Stories, scenario JSONs, and native tests paired with targets or owned code |
| `all_linked` | Sorted deduplicated union of every linked path (never truncated to 4 or any cap) |

- **Non-prompt links:** scenario `.json` links paired Story & referenced prompts; `.ui.svg` links referencing prompts, app-maps, & paired Stories/scenarios; `app-map.json`/`app/maps/*.json` links referenced prompts, `.ui.svg`, & Stories.
- **Code & product links:** owned code links owning prompt(s) and their paired Stories/scenarios/tests; `product/map.md` and `product/plan.md` link Markdown links plus backticked and in-repo PDD paths.
- **Compact `graph_facts`:** target `kind` (`native-only`, `checkable`, `story`), `declared_links` (`## Dependencies`), directed `cycles`, `layering_violations` (`checkable -> native-only`), and `native_only_targets`.

### Adaptive checklist routing (`skills/pdd/references/review/*.md`)

| Checklist | `single` / `single-verify` | `adaptive` auto-selection rule |
|---|---|---|
| `contract` | Always | Always |
| `interfaces` | Off | Target is contract, `.ui.svg`, app-map, or code, or has outgoing/incoming links, linked contracts, or `kind: native-only` target/neighbor |
| `trace` | Off | Target is Story, scenario `.json`, `product/map.md`/`product/plan.md`, or test, or any of those are changed or paired |
| `abuse` | Off | Target is `kind: native-only` or touches auth/trust/identity/role/tenant/permission, money/pricing/billing/payment/ledger/balance, or security/crypto/secret/sandbox/injection/path-traversal (never solely generic ports) |
| `design` | Off | Only when >= 1 target `.prompt.md` is `isNew` or `> 350` lines; never on ordinary edits |

Record `checklist_reasons` mapping each selected checklist in `REVIEW_CHECKLISTS` to triggering rule(s).

### Anti-noise funnel, read-only execution, cache, and failures

```mermaid
flowchart TD
  A["Resolve scope, manifest, checklists"] --> B{"Cache hit?"}
  B -- "Yes" --> G["Merge Tier-0 errors and render"]
  B -- "No" --> C["Run read-only Finder"]
  C --> D{"Valid JSON?"}
  D -- "No" --> H["Mark incomplete; skip cache"]
  D -- "Yes" --> E["Verify quotes on disk"]
  E --> F{"Run verifier?"}
  F -- "Yes" --> I["Apply verdicts, rank, cap, cache"]
  F -- "No" --> I
  I --> G
```

- **Read-only access:** standalone runs call `runReadonlyAgent` via `runStepAgentProcess` (`disableTools: false`, `cwd: realRoot`, `tools: "Read,Glob,Grep"`) for OS/plan read-only reads without editing files.
- **Tool-read directives:** `buildAdaptiveLintPrompt` adds `REQUIRED TOOL STEP (interfaces)` (read linked neighbor prompts/contracts from `LINKED-FILE MANIFEST` before JSON) when `interfaces` is active, and `REQUIRED TOOL STEP (trace)` (read paired Stories and scenario/test JSONs) when `trace` is active.
- **Quote verification:** normalize smart quotes (`“”‘’`) to ASCII and collapse whitespace; search `±10` lines around reported `line`, then full file, rewriting `line` to exact verified disk line.
- **Cross-file quotes & drops:** `interfaces` and any `cross_file`/`cross_file_quote` finding require two distinct valid files (`cross_file` distinct from `file` across all checklists) with both verified on disk. Drop unverified candidates silently, record `quote_dropped`, and print `<N> findings dropped (unverified quote)` when positive.
- **Single-finding-per-defect rule:** Finder emits at most one finding per root defect using strongest tag (`interfaces` > `abuse` > `trace` > `contract` > `design`).
- **Second-eyes verifier:** skipped in `single`; runs in `single-verify` and `adaptive` when `quote_verified` is at least `verifyMin`. Disproves weak, stylistic, duplicate, or out-of-scope warnings and drops `abuse` findings lacking a concrete `test_idea`.
- **Trace preservation:** verifier keeps `trace` findings when a concrete prompt rule, Story criterion, or `product/map.md` rule truly lacks covering test/scenario steps or contradicts its paired Story/test.
- **Ranking & 7-cap:** deduplicate, sort by severity (`high` > `medium` > `low`), checklist priority (`abuse`, `contract`, `interfaces`, `trace`, `design`), then original order; cap at `7` (`MAX_AI_LINT_FINDINGS`, `cap7_dropped`).
- **Funnel metrics (`--json`, `schema_version: "pdd.ai-lint.v2"`):** always emit `raw_candidates`, `quote_verified`, `quote_dropped`, `verifier_ran`, `verifier_kept`, `verifier_dropped`, `cap7_dropped`, `final_count`.
- **SHA-256 cache:** hash mode, provider, model, `verifyMin`, `review.scope`, active checklist contents, targets + `isNew`, every `manifest.all_linked` file, and `graph_facts` into `.pdd/cache/lint/<sha256>.json` (atomic writes, symlink checks).
- **Cache hygiene:** seed `.pdd/.gitignore` (`*\n`, `flag: "wx"`, symlink-checked) before cache writes; never cache incomplete, failed, or unverified-when-required runs.
- **Fail-visible runs:** on Pass 1/2 failure, timeout, or unparseable JSON, set `ai_status` to `"incomplete"` or `"unavailable"`, emit `AI lint incomplete/unavailable (<provider>): <reason>`, and never print green `0 advisory findings`.

### Hidden host-plumbing modes

| Flag | Input | Output |
|---|---|---|
| `--ai-emit-pack` | Targets | `pdd.ai-lint-pack.v1` JSON (metadata, cache status, manifest, graph facts, prompt, JSON schema); `0` AI calls |
| `--ai-emit-verify PATH` | Raw Pass 1 JSON (`PATH` / `-` stdin) | Deterministic quote verify -> `pdd.ai-lint-verify-pack.v1` (`needs_verify`, `candidates`, `quote_dropped`, `funnel`, `verify_prompt`, `json_schema`) |
| `--ai-apply PATH` | Raw Pass 1, `{ candidates, verifier }`, or `{ verify_pack, verifier }` (`PATH` / `-`) | Apply verdicts & 7-cap, merge Tier-0 errors, render text or `pdd.ai-lint.v2` |

- **`--ai-apply` guards:** exit `2` on stale `verify_pack.cache_key` mismatch; preserve candidate IDs across re-verification; mark malformed explicit verifier payloads `ai_status: "incomplete"` without caching; skip cache when required verification (mode other than `"single"`, `quote_verified` at least `verifyMin`) is omitted.

## Operations

Module: `src/cli/ai-lint-engine.mjs`.

| Operation | Input | Output | Calls | Errors |
|---|---|---|---|---|
| `AI_LINT_MODES`, `REVIEW_CHECKLISTS`, `MAX_AI_LINT_FINDINGS` | — | Constants (`7` cap) | None | None |
| `loadBaseTrustedReviewScope` | Base ref, root | Scope filter or `null` | `compileGlobMatcher` | None |
| `collectLinkedManifest` | Targets, files, readers | Manifest + `graph_facts` | `extractDependencyLinkTargets`, `isNativeOnlyPrompt`, `scenarioPromptRefs`, `isContractDocPath`, `isCustomRuleTestFile` | None |
| `selectReviewChecklists` | Targets, manifest, `mode` | Checklists + reasons | `countFileLines` | None |
| `normalizeQuoteText`, `verifyQuoteOnDisk`, `verifyCandidateFindings` | Quote / candidates, readers | Verified list + `quote_dropped` | None | None |
| `buildAdaptiveLintPrompt`, `buildVerifierPrompt` | Targets/candidates, context | Prompt string | None | None |
| `applyVerifierDecisions`, `rankAndCapFindings`, `computeAiLintCacheKey` | Findings / inputs | Filtered/ranked list / SHA-256 hex | None | None |
| `runAdaptiveAiLint` | `options`, `ports` | Exit code + output | `lintRepoProject`, `isLintableStoryPath`, `resolveDefaultBaseRef`, `scanMarkdownLinesAndFences`, `runStepAgentProcess`, `knownSecretValues`, `redactSecrets` | Exit `1` or `2` |
