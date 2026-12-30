# Offline lint, SVG prompt cards, scenarios, screen comparison, and stateless proofs

Owner: lint-and-prove

## Entity map

```mermaid
erDiagram
    PromptSpine {
        string path PK "canonical repo-relative prompt path"
        string part "owning product part"
        bool native_only "kind native-only flag"
    }
    ScenarioSpec {
        string story_path FK "paired Story path"
        string schema_version "pdd.scenario.short.v1 or program-scenario.v1"
        string entry_path FK "default PromptSpine entry"
    }
    VerifyPath {
        string id PK "unique verify recipe id"
        string scope "nullable integration or part scope"
        string tier "nullable simulated local-live real-host adversarial"
    }
    ProveReceipt {
        string schema_version "pdd.prove.v2"
        string mode "verify or bug-contrast"
        string outcome "Proved Failed Not proved"
        int exit_code "0 Proved 1 Failed 2 Usage 3 Not proved"
    }
    LintFinding {
        string path "repo-relative file path"
        int line "1-based line number"
        string code "stable rule code"
        string severity "error warn info"
    }
    PromptCardSvg {
        string prompt_path FK "source PromptSpine path"
        string theme "auto light dark"
        string status "written unchanged fresh stale missing invalid skipped"
    }
    ScreenCompareResult {
        string url "tested local or preview URL"
        string drawing_path "reference .ui.svg path"
        bool passed "all checks passed"
    }
    ArchGraphSnapshot {
        string schema_version "pdd.arch-graph.v1"
    }
    MigrationPlan {
        string schema_version "pdd.migration-plan.v1"
        string plan_id PK "sha256 of the plan"
    }
    SlicePlan {
        string schema_version "pdd.slices.v1"
        bool present "Runs table found"
        bool has_owns "Owns column declared"
        bool valid "zero DAG or ownership errors"
    }
    BlindSurfaceManifest {
        string schema_version "pdd.blind-surface-manifest.v1"
        string sha256 PK "canonical sorted surface digest"
        int file_count "admitted public files"
        bool isolated_ok "zero internal files admitted"
    }
    BlindAuditFinding {
        string id PK "sequential BA-NNN id"
        string severity "critical high medium low info"
        string category "canary-leak cold-start-sla surface-missing doc-cli-parity template-leak fixture-leak protocol-conformance security-invariant isolation-violation"
    }
    BlindAuditReport {
        string schema_version "pdd.blind-audit.v1"
        bool dry_run "true when AI reviewer skipped"
        string outcome "Proved Failed Not proved"
        int exit_code "0 Proved 1 Failed 2 Usage 3 Not proved"
    }

    PromptSpine ||..o{ ScenarioSpec : "tested by steps"
    PromptSpine ||..o| PromptCardSvg : "renders SVG card"
    PromptSpine ||..o{ ArchGraphSnapshot : "populates nodes"
    PromptSpine ||..o{ LintFinding : "checked by lint"
    ScenarioSpec ||..o{ LintFinding : "checked by scenario lint"
    SlicePlan ||..o{ LintFinding : "reports DAG and ownership defects"
    VerifyPath ||..o{ ProveReceipt : "executed in receipt"
    LintFinding ||..o{ ProveReceipt : "summarized in lint"
    ScreenCompareResult ||..o{ LintFinding : "compares rendered page"
    BlindSurfaceManifest ||..|| BlindAuditReport : "pins isolated surface"
    BlindAuditReport ||..o{ BlindAuditFinding : "reports consumer defects"
    BlindAuditReport |o..o| ProveReceipt : "proves adversarial tier"
```

## Records

### PromptSpine
Writer: prompts/cli/prompt-draw.prompt.md. Parsed structural spine of one `.prompt.md` file from frontmatter, the `Inputs, outputs & dependencies` block, shared state, and external ports.

| Field | Type | Req | Rules |
|---|---|---|---|
| path | text | yes | Canonical repo-relative `.prompt.md` path. |
| part | text | yes | Owning part ID from `product/map.md`, or parent directory name. |
| title | text | yes | First H1 heading outside code fences. |
| native_only | bool | yes | True when frontmatter declares `kind: native-only`. |
| entries | array | yes | Interface table rows `{ name, tags, takes, returns, calls, errors, exits }`. |
| contract_refs | array | yes | `contracts/<topic>.md#<section>` links; total referenced closure stays under 64 KiB. |
| prompt_refs | array | yes | Relative `.prompt.md` dependency links checked for cycles and product boundaries. |
| shared_state | array | yes | `## Shared state` keys tagged against `contracts/world.md` (`r/w`, `reads`, `stores`, `not in world.md`). |
| ports | array | yes | `<port>.<op>` names from `## External ports` and `## Port bindings`. |

### ScenarioSpec
Writer: prompts/cli/scenario-compile.prompt.md. Authored grouped Short JSON under `tests/` or `test/runtime/`, with an in-memory `prompt-runtime.program-scenario.v1` representation for execution.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | text | wire only | `prompt-runtime.program-scenario.v1`. Compatibility reads also accept the legacy `pdd.scenario.short.v1` header. |
| story_path | text | wire only | Repository-relative Story path resolved by filename. |
| entry_path | text | no | Default [PromptSpine](#promptspine) entry for steps omitting `entry_path`. |
| initial_world | object | yes | Starting world object, optional `$seed` file, and `set` pointer overrides. |
| simulation | object | no | Port bindings (`fixture.lookup`, `key-value.put`, `collection.merge`, `blob.write`, `port.write`); world writes must target keys in `contracts/world.md` or `initial_world`. |
| steps | array | yes | Ordered `{ id, entry_path, op, input, checks, expected_error, target? }` steps (warn above 15). Optional inline step-level `"target": "prompt" \| "both"` (default `"both"`) marks a single step Prompt-Space-only in mixed-module edits (check objects retain their assertion-surface `"target"` field); stripped on the hosted wire and skipped cleanly by `--target code`. |
| criteria | array | wire only | Criterion ID and text pairs from the paired Story for the checks in this document. |

An authored Story keeps one single source-of-truth scenario file (`tests/<name>.json` or `test/runtime/<name>.json`) edited directly in place — never separate `.delta.json` companion files. Each step groups its check tuples or check objects by the exact bold name from its Story. Setup steps may omit checks. When genuinely separate scenarios exist as sibling files, each has its own starting world and supplies exact coverage together.

### VerifyPath
Writer: prompts/cli/prove.prompt.md. One verification recipe under `verify.checks` (alias `verify.paths`) in `pdd.json`.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Unique identifier matching `^[A-Za-z0-9][A-Za-z0-9_.:-]{0,63}$`. |
| name | text | no | Check label. Defaults to the ID. |
| when | array | yes | Non-empty repo-relative globs matching touched production surfaces. |
| run | text | yes | Non-blank shell command executed when `when` matches. |
| needs | array | no | Required host capabilities (`cargo`, `node`, `npm`, `python3`); missing caps yield `Not proved` (`exit 3`). |
| scope | text | no | Optional scope tag (`integration`, `cross-part`, `journey`, `e2e`). |
| tier | text | no | `simulated`, `local-live`, `real-host`, or `adversarial`. |

### ProveReceipt
Writer: prompts/cli/prove.prompt.md. Deterministic JSON receipt (`pdd.prove.v2`) emitted by `pdd prove` for diff-scoped verification or isolated base-vs-head bug-contrast proofs.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | text | yes | `pdd.prove.v2`. |
| mode | text | yes | `verify` or `bug-contrast`. |
| outcome | text | yes | `Proved`, `Failed`, or `Not proved`. |
| exit_code | integer | yes | `0` Proved, `1` Failed, `2` Usage, `3` Not proved. |
| baseRef | text | yes | Base Git ref compared against current head. |
| baseSha | text | no | 40-char merge-base commit SHA or the exact base commit in exact contrast mode. |
| headSha | text | no | 40-char HEAD commit SHA. |
| proofScope | text | yes | `commit`, `working-tree`, or `unknown`; `--require-clean` fails closed (`exit 3`) when dirty. |
| trustMode | text | no | `base` by default or with `--trust-base`. `worktree` only with `--trust-worktree`. Applies to branch verification. |
| touchedFiles | array | yes | Canonical diff-scoped file paths against `base_ref`. |
| checks | array | yes | Executed [VerifyPath](#verifypath) outcomes, exit codes, durations, and proof tiers. |
| proofTiers | object | no | Summarized branch-verification proof tiers (`simulated`, optional `localLive`, `realHost`, `adversarial`), each with `{ label, status, runs }`. |
| nativeOnlyBoundaries | array | no | Modified non-Prompt-Space files owned by `kind: native-only` prompts (`{ path, prompts, covered }`); omitted when none changed, discovery failed, or commands were blocked. |
| timeoutMinutes | integer | no | Per-step wall-clock limit selected for branch verification. |
| isolated | bool | no | True when branch isolation was requested, including lint-only runs. |
| lockWaitMs | integer | no | Milliseconds spent waiting for the worktree lock, zero for uncontended or isolated verification. |
| summary | text | no | `Lint clean · no code files changed` for successful prompt-only proof. |
| liveTestRunbook | text | no | `.pdd/live-test.md` when the runbook exists. |
| test | object | no | Selected test command, exit code, duration, and execution summary. |
| lint | object | yes | Offline lint `{ ok, errors, warnings }` summarized from [LintFinding](#lintfinding). |
| blindAudit | object | no | Verified blind-consumer audit summary `{ status, manifestSha256, fileCount, headSha, outcome }` from `.pdd/cache/blind-audit.json` ([BlindAuditReport](#blindauditreport)); promotes `proofTiers.adversarial` to `adversarial (blind-consumer)=Proved` only when non-dry-run, `HEAD` matches, and live manifest SHA-256 matches. |
| notProvedReasons | array | yes | Coded reasons whenever `outcome` is `Not proved`. |

## Messages

### LintFinding
Emitted by offline `pdd lint` and advisory `pdd lint --ai` for one violation with file, line, invariant, and fix; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| path | text | yes | Canonical repo-relative file path (prompt, Story, [ScenarioSpec](#scenariospec), contract, drawing, or code). |
| line | integer | yes | 1-based line number. |
| code | text | yes | Stable code (`contract-anchor-missing`, `product-boundary-violation`, `pdd-config-invalid`, `broken-prompt-header`, `prompt-dependency-cycle`, `dropped-negative-probes`, `slice-duplicate-run`, `slice-unknown-need`, `slice-dependency-cycle`, `slice-empty-owns`, `slice-invalid-owns-path`, `slice-claims-frozen-stage0`, `slice-owns-overlap`, `slice-overloaded`, `slice-stories-unparseable`). |
| category | text | yes | `prompt dependency`, `product boundary`, `slice plan`, `prompt ownership`, `Story hygiene`, `svg layout`, `markdown integrity`, `diff gate`, or `ai-lint`. |
| severity | text | yes | `error`, `warn`, or `info`; Offline errors exit `1`. Offline warnings exit `1` when the count exceeds the requested limit. AI findings stay advisory. |
| message | text | yes | Violation detail, invariant, and fix; AI findings require verified file:line quotes. |
| rerun | text | no | Suggested command (`pdd lint`, `pdd lint --diff`, `pdd prove`). |

### PromptCardSvg
Produced by `pdd draw [PATH...] [--check] [--theme auto|light|dark] [--out-dir PATH]` from a [PromptSpine](#promptspine); deterministic static SVG output (`920` px compact width, expanding up to `1120` px when structured object tables are present) or check result, never saved as runtime state.

| Field | Type | Req | Rules |
|---|---|---|---|
| prompt_path | text | yes | Source [PromptSpine](#promptspine) path. |
| svg_path | text | yes | Mapped `<stem>.prompt.svg` under `.pdd/cards/` or `--out-dir` (fail-closed on collisions). |
| theme | text | yes | `auto`, `light`, or `dark` (WCAG contrast `>= 4.5` verified in light and dark). |
| status | text | yes | `written`, `unchanged`, `fresh`, `stale`, `missing`, `orphan`, `invalid`, or `skipped`. |
| svg | text | no | Byte-for-byte deterministic SVG XML payload when valid. |
| metrics | object | no | Card metrics (`entries`, `inputs`, `outputs`, `merged`, `inline`, `crossings`, `deps`, `width`, `height`, `bytes`). |
| problems | array | yes | Geometry or overflow errors; non-empty `problems` fails closed without overwriting disk. |
| sha256 | text | no | Lowercase SHA-256 digest of rendered SVG bytes. |

### ScreenCompareResult
Returned by `pdd test --screen URL --drawing PATH [--look] [--full-page] [--json]` using headless Chrome/Chromium with zero AI calls; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| url | text | yes | Rendered local or preview URL. |
| drawing_path | text | yes | Repo-relative `.ui.svg` reference drawing path. |
| passed | bool | yes | True when all required parts, label ownership, order, and look checks pass. |
| look_checked | bool | yes | True when `--look` checked canvas color, box fills/strokes, and spacing tolerances. |
| full_page | bool | yes | True when `--full-page` included below-the-fold scrollable content. |
| viewport | object | yes | `{ width, height }` in pixels matching the `.ui.svg` viewBox. |
| rows | array | yes | Ordered `{ part, kind, expected, actual, status }` rows surfacing mismatches like [LintFinding](#lintfinding). |

### ArchGraphSnapshot
Returned by `pdd status --graph [--no-git]` as deterministic JSON (`pdd.arch-graph.v1`) derived from prompts, contracts, drawings, Stories, scenarios, code headers, and product tables; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | text | yes | `pdd.arch-graph.v1`. |
| parts | array | yes | Declared parts from `product/map.md ## Parts`. |
| architecture_docs | array | yes | Present architecture docs (`product/architecture.md`). |
| nodes | array | yes | Sorted nodes (`prompt`, `contract`, `drawing`, `story`, `scenario`, `code`) with [PromptSpine](#promptspine) metadata and `build_module`. |
| edges | array | yes | Sorted edges (`depends_prompt`, `uses_contract`, `uses_drawing`, `owns_code`, `tests_scenario`, `verifies_story`, `world_writer`). |
| boundaries | array | yes | Parsed `product/plan.md ## Boundaries` rows (`from`, `to`, `what_crosses`, `contract`, `line`). A row with multiple distinct destinations includes `contracts` in cell order. `contract` is the first destination. |
| world_writers | array | yes | Single-writer `{ key, writer, source, line }` rows from `contracts/world.md`. |

### MigrationPlan
Returned by `plan_prompt_batches` as deterministic JSON (`pdd.migration-plan.v1`): which JavaScript or TypeScript modules move into prompt space, in which batches, and which dependencies keep running as code. Derived from file text only; never saved by the planner.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | text | yes | `pdd.migration-plan.v1`. |
| plan_id | text | yes | `plan:` plus the sha256 of the plan without this field. The same files and inputs give the same ID in any file order. |
| language | text | yes | `javascript` (covers `.js`, `.mjs`, `.cjs`, `.jsx`, `.ts`, `.mts`, `.cts`, `.tsx`). |
| limits | object | yes | `max_batch_files`, `max_batch_bytes`, `max_modules_read`. |
| selections | array | yes | Sorted, de-duplicated selections as given: module ID, file path, or `module#operation`. |
| modules | array | yes | Selected modules and the modules they import directly, sorted by `id`. Each has `role` (`selected`, `code`, `prompt`), pinned `files` (`path`, `sha256`, `bytes`), `operations`, `exports` (`name`, `kind`, `signature?`, `returns?`, `overloads?`: the other signatures of an overloaded function), `contract_digest` (exports, domain errors and effects), `implementation_digest`, and optional `owner_prompt`, `scc`, `domain_errors`, `effects`, `externals`. |
| edges | array | yes | Import edges of all code that runs: the selected modules and the code modules they reach through required imports, stopping at prompts. `from`, `to`, `kind` (`import`, `type`, `reexport`, `require`, `dynamic`), `required`, `path`, `line`, `specifier`, `names`, and `target`, the file the specifier resolved to (after extensions, `index` files and `tsconfig.json` path aliases). Sorted by `from`, `to`, `kind`, `line`, `specifier`. |
| batches | array | yes | Dependency order. Each has `id`, `modules`, `cycle`, `prerequisites`, `contract_refs` (`module`, `route` `code` or `prompt`, `names`, digests), `files`, `bytes`, `key`, `blocked`. `key` changes only when the batch's own files, the contracts it calls, or the contracts of the prerequisite modules it calls change. |
| blocked | array | yes | Sorted selected module IDs that cannot be migrated yet. |
| build_inputs | array | yes | Nearest `package.json` and `tsconfig.json` (or `jsconfig.json`) of each file that runs, and the config files it extends or refers to, with `sha256`. |
| diagnostics | array | yes | Sorted `{ code, severity, module?, path?, line?, specifier?, message, options[] }`. An `error` blocks its module and every selected module that needs it, directly or through code modules. |

### CaseInventory

Taken by `generatePromptBatch` (`pdd.case-inventory.v1`) and written by the capture of #4262: the cases the original code was seen to pass, frozen for one batch of a [MigrationPlan](#migrationplan) before any prompt is written. Never sent to the provider that writes the prompt.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema | text | yes | `pdd.case-inventory.v1`. |
| inventory_id | text | yes | `cases:` plus the sha256 of the record without this field. Any later edit makes it invalid. |
| plan_id | text | yes | The plan the cases were captured for. |
| batch | text | yes | The batch ID. |
| batch_key | text | yes | The batch's `key` at capture time. A different key means the cases are stale. |
| sources | array | yes | `{ path, sha256 }` of every file the capture ran. A changed file makes the cases stale. |
| rules | object | yes | Reviewed comparison rules. Empty means exact comparison only. |
| cases | array | yes | In order. Each has `case_id` (kebab-case, unique), `module` (in the batch), `origin` (`existing-test`, `contract`, `request`, `reviewed`, `challenge`), `ref`, `summary`, `held_out`, `initial_world` (object), `resources` (`{ resource, mode, digest }` it ran with), `runs` (identical runs from a clean state, at least 2) and `steps`. |
| cases[].steps | array | yes | At least 1. Each has `step_id` (kebab-case), `operation` (exported by the case's module), `input` (literal object keyed by parameter name), `outcome` and, when the case uses a resource, `effects`. |
| cases[].steps[].outcome | object | yes | Whole outcome only: `{ status: "returned", result }` or `{ status: "domain-error", error: { code } }`. |
| cases[].steps[].effects | array | when the case has resources | `{ resource, access: "read" \| "write", count }` as observed. An empty count is `0`, never left out. |
| cases[].steps[].trace | array | no | Each resource call in order: `{ resource, access: "read" \| "write", args, result? }`. `args` is a JSON array, `result` any JSON value. No other keys. |
| cases[].steps[].calls | array | no | Each call to code outside the batch in order: `{ module, operation, input, outcome }`. `input` is an object keyed by parameter name and `outcome` a whole outcome. Both are left out when a value is not plain JSON or must stay on this machine. `[]` means no call was made; without the field, calls were not recorded. |
| cases[].final_resources | array | no | The resources after the case, in the same `{ resource, ... }` shape as `resources`. |

### LocalComparison

Written by `generatePromptBatch` (`pdd.local-comparison.v1`) beside each staged test, at `.pdd/local-comparison/<test path>`, and read during discovery for a local comparison (#4268). It holds what a [CaseInventory](#caseinventory) case saw beyond its outcome. Scenario steps accept no such keys, so it is never inside the test. `.pdd/local-comparison/.gitignore` keeps it out of Git and `pdd lint`.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema | text | yes | `pdd.local-comparison.v1`. |
| test_path | text | yes | The test this record belongs to, such as `tests/runtime/checkout.buy-two-of-one.json`. |
| case_id | text | yes | The case the test came from. |
| resources | array | yes | The case's `resources`: the starting state. |
| final_resources | array | no | The case's `final_resources`. Left out when the case has none. |
| steps | array | yes | Per step in order: `step_id`, then `effects`, `trace` and `calls` when the step has them. |

### SlicePlan
Derived offline from `product/plan.md ## Runs` by `pdd lint` and `pdd status --slices [--json]` as deterministic JSON (`pdd.slices.v1`) for topological parallel slice waves and disjoint write-boundary enforcement; never saved.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | text | yes | `pdd.slices.v1`. |
| plan_path | text | yes | Canonical repo-relative plan path (default `product/plan.md`). |
| present | bool | yes | True when an unfenced `## Runs` table declares a `Run` header and at least one run row; when false, `has_owns` is `false`, `valid` is `true`, and `waves`, `rollup_commands`, and `findings` are `[]`. |
| has_owns | bool | yes | True only when `present` is true and `## Runs` declares an `Owns` column; false keeps legacy plans 100% backward compatible with zero ownership findings. |
| valid | bool | yes | True when `findings` contains zero errors; false forces `mode: "invalid"`, `ready: []`, `blocked: []`, `waves: []`, and `rollup_commands: []` fail-closed. |
| mode | text | yes | `"serial"`, `"split"`, `"slices"`, or `"invalid"` (always `"invalid"` when `valid` is false). |
| max_workers | integer | yes | Maximum parallel Wave 1 workers (`5`). |
| frozen_stage0_paths | array | yes | Stage 0 protected paths that Stage 1+ runs may never claim (`["product/", "contracts/", "pdd.json", "AGENTS.md", "CLAUDE.md", ".gitattributes", ".pdd/"]`). |
| ready | array | yes | Wave 1 slice entries sorted heaviest-first with worker-scoped `brief` and `verify_commands`; empty when `present` or `valid` is false. |
| blocked | array | yes | Wave 2+ blocked slice summaries (`run`, `wave`, `blocked_by`, `weight`, `owns`); empty when `present` or `valid` is false. |
| waves | array | yes | Ordered 1-based `{ wave: int, slices: { run, part, slice, stories, needs, owns, contract_owns?, shared_surfaces, is_journey, line, weight, brief, verify_commands, split_from? }[] }` topological waves; empty when `present` or `valid` is false. |
| rollup_commands | array | yes | Deterministic post-wave rollup commands (`["pdd draw", "pdd lint", "pdd test --no-open"]`, plus `"pdd test --journeys --no-open"` when any run has `is_journey: true`); empty when `present` or `valid` is false. |
| findings | array | yes | Sorted [LintFinding](#lintfinding) errors (`slice-duplicate-run`, `slice-unknown-need`, `slice-dependency-cycle`, `slice-empty-owns`, `slice-invalid-owns-path`, `slice-claims-frozen-stage0`, `slice-owns-overlap`) and non-blocking warnings (`slice-overloaded`, `slice-stories-unparseable`). |

### BlindSurfaceManifest
Writer: prompts/cli/blind-audit.prompt.md. Deterministic manifest (`pdd.blind-surface-manifest.v1`) of the mechanically isolated consumer-visible workspace built by `pdd audit --blind`.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | text | yes | `pdd.blind-surface-manifest.v1`. |
| sha256 | text | yes | 64-char lowercase SHA-256 hex digest of canonically sorted `<path>\t<sha256>\t<size_bytes>\n` lines across `files` (empty string hashes to `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`). |
| file_count | integer | yes | Exact count of admitted public consumer deliverables in `files`. |
| total_bytes | integer | yes | Sum of `size_bytes` across `files`. |
| files | array | yes | Path-sorted `{ path, sha256, size_bytes, surface }` rows where `surface` is `prd`, `readme`, `product-map`, `contract`, `docs`, `landing`, `openapi`, or `story` (only when `--include-stories` is set). |
| excluded_counts | object | yes | Exact counts `{ internal_code, private_tests, prompts, user_stories, git_metadata, internal_state, build_artifact, secrets, symlinks, unsafe_paths, non_public }` of excluded candidates. |
| excluded_symlinks | array | yes | Sorted repo-relative paths skipped because any component or target was a symlink. |
| isolated_ok | bool | yes | True only when zero excluded, symlink, secret, internal-code, private-test, prompt, or `.git` files exist in the blind surface. |

### BlindAuditFinding
Emitted inside [BlindAuditReport](#blindauditreport) for one consumer-visible defect, security leak, SLA breach, or surface parity failure.

| Field | Type | Req | Rules |
|---|---|---|---|
| id | text | yes | Deterministic sequential ID (`BA-001`, `BA-002`, ...) assigned after severity/category/source sorting. |
| severity | text | yes | `critical`, `high`, `medium`, `low`, or `info`. `critical` and `high` admitted findings block (`exit 1`). |
| category | text | yes | `canary-leak`, `cold-start-sla`, `surface-missing`, `doc-cli-parity`, `template-leak`, `fixture-leak`, `protocol-conformance`, `security-invariant`, or `isolation-violation`. |
| title | text | yes | Single-line summary without raw secret or canary values. |
| summary | text | yes | Concrete defect detail and observed values; canary tokens are replaced with `sha256:<first12>`. |
| evidence | array | yes | Non-empty `{ source, line?, excerpt }` citations pointing strictly to blind-surface files or live probe targets. |
| repro | object | yes | `{ status, command?, script_path?, exit_code? }` where `status` is `not-required`, `verified-fails-head`, `rejected-no-repro`, or `rejected-did-not-fail`. |
| recommendation | text | yes | Concrete remediation action. |

### BlindAuditReport
Writer: prompts/cli/blind-audit.prompt.md. Structured JSON report and receipt (`pdd.blind-audit.v1`) emitted by `pdd audit --blind` and persisted to `.pdd/cache/blind-audit.json` on non-dry-run runs.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | text | yes | `pdd.blind-audit.v1`. |
| mode | text | yes | Always `blind-consumer`. |
| dry_run | bool | yes | True when `--dry-run` skipped live AI oracle execution; dry-run receipts never satisfy `pdd prove`. |
| include_stories | bool | no | True when `--include-stories` admitted `user_stories/**/*.md` into the manifest (default `false`); honored by `pdd prove` when recomputing the live manifest SHA-256. |
| head_sha | text | no | 40-char Git `HEAD` SHA when inside a Git repository; `null` outside Git. |
| base_ref | text | no | Pinned Git ref supplied via `--base REF` for anti-laundering surface grounding, or `null` for working tree. |
| blind_surface_manifest | object | yes | Embedded [BlindSurfaceManifest](#blindsurfacemanifest). |
| discovered_surfaces | object | yes | `{ endpoint?, mcp_url?, cli_bin?, cold_start_sla_ms, probes[] }` recording live black-box discovery metadata. |
| oracle | object | yes | `{ mode, provider?, model?, effort?, status, warning? }` where `mode` is `offline-dry-run`, `deterministic-probes`, or `ai-blind-consumer`, and `status` is `skipped-dry-run`, `completed`, or `unavailable`. |
| repro_gate | object | yes | `{ required, admitted, rejected_unreproduced }` summarizing `--require-repro` enforcement. |
| summary | object | yes | `{ outcome, exit_code, critical, high, medium, low, info, total_findings }` counting admitted findings only (`0` Proved, `1` Failed, `2` Usage, `3` Not proved). |
| findings | array | yes | Sorted [BlindAuditFinding](#blindauditfinding) entries. |
| export_path | text | no | Exported inspection directory when `--export-bundle PATH` was requested. |
