# Autopilot safety gates

Checks repository Autopilot policy, North-Star `PRD.md` and `product/plan.md` token budgets from the base branch, validates exact-commit proof receipts with Full-Flow Live Coverage & Missed-Places Audits, and decides whether a pull request may auto-merge or wait in the Founder Inbox.

Honor-system workflow rules fail silently when a pull request edits its own policy or `PRD.md`, bloats `PRD.md` or `product/plan.md` past budget, reuses a stale proof receipt, skips end-to-end live coverage, adds undeclared public surface, or self-approves a change. Three stateless offline checks fail closed on policy drift, PRD or product-plan bloat, missing real-surface or full-flow proof, undeclared surfaces, or unauthorized merges before any merge happens.

**In short**
- Starts when a person, `/autopilot`, or `pdd autopilot watch` runs `pdd autopilot check-policy`, `pdd autopilot verify-receipt`, or `pdd autopilot ship-check`.
- Limits: policy files and `PRD.md` are read strictly from the base ref, `PRD.md` warns above `4000` tokens and refuses above `5000` tokens (`ceil(chars / 4)`), `product/plan.md` stays within `product_plan_max_tokens` (default `6000`), commit SHAs are `7` to `40` hex characters (`40` hex in CLI runs), receipts use schema `pdd.autopilot.receipt.v1` or `pdd.autopilot.receipt.v2` with `mocked_only: false`, and Founder Inbox `[SHIP]` cards stay within `10` lines with sanitized single-line fields.
- When it says no: returns `ok: false` with exact violation codes (`invalid_workflow_frontmatter`, `invalid_mode`, `invalid_code_space`, `invalid_max_concurrent`, `invalid_max_turns`, `invalid_max_cost_usd`, `invalid_draft_pr_only`, `invalid_max_repair_rounds`, `invalid_protected_paths`, `invalid_product_plan_budget`, `retired_triage_label`, `empty_prd`, `prd_over_hard_budget`, `prd_deleted`, `empty_product_plan`, `product_plan_over_budget`, `product_plan_deleted`, `protected_path_modified`, `invalid_schema`, `missing_head_sha`, `invalid_head_sha`, `stale_head_sha`, `invalid_prompt_space_receipt`, `invalid_repro_before`, `mocked_only_proof`, `invalid_live_after`, `invalid_coverage_audit`, `missed_places_remaining`, `missing_full_flow_live`, `uncovered_surface`, `review_not_ship`, `blocking_findings`, `stale_review_sha`, `missing_review_session`, `self_review_forbidden`, `missing_model_family`, `same_family_review`, `review_missed_places_unverified`, `review_live_flows_unverified`, `undeclared_surface`, `ci_not_green`, `head_sha_diff_mismatch`, `same_base_and_diff`, `untrusted_base_ref`, `observe_mode_inbox_only`, or `gate_failed`) and never approves a merge.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/autopilot-gates](../../.pdd/cards/cli/autopilot-gates.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `check_policy` | `{ base_ref: text, diff_ref: text, workflow_md?: text, triage_md?: text, prd_md?: text, diff_prd_md?: text, product_plan_md?: text, diff_product_plan_md?: text, changed_files: text[] }` | `{ ok: bool, mode: text, code_space: text, max_concurrent: text or int, draft_pr_only: bool, max_repair_rounds: int, max_turns?: int, max_cost_usd?: number, base_ref: text, diff_ref: text, protected_paths: text[], product_plan_max_tokens: int, env: object, prd_tokens?: int, product_plan_tokens?: int, violations: { code: text, message: text, path?: text }[], warnings?: { code: text, message: text, path?: text }[] }` | — | — |
| `verify_receipt` | `{ receipt: object, head_sha: text }` | `{ ok: bool, head_sha: text, violations: { code: text, message: text, path?: text }[], summary?: { issue?: text, pr?: text, title?: text, builder_family?: text, reviewer_family?: text, reviewed_sha?: text } }` | — | — |
| `ship_check` | `{ policy_result: object, receipt_result: object, ci_green: bool, profile_mode?: text, draft_pr_only?: bool, declared_surface_delta?: text[], observed_surface_delta?: text[] }` | `{ ok: bool, decision: text, code: text, mode: text, violations: { code: text, message: text, path?: text }[], inbox_card?: text }` | — | — |

## Dependencies

- [ReceiptV2](../../contracts/autopilot.md#receiptv2)

</details>

## From base policy to merge decision

Elena finishes a bug fix at commit `abc1234` and runs the three Autopilot safety gates before landing her pull request. First, `check_policy` reads `WORKFLOW.md`, `PRD.md`, `.pdd/autopilot/triage.md`, and `product/plan.md` from `origin/main`, checks that `PRD.md` stays within `4000` warning / `5000` hard tokens and `product/plan.md` stays within `product_plan_max_tokens`, enforces `WORKFLOW.md` run limits, and compares diff paths against protected globs including `PRD.md`. Next, `verify_receipt` checks her JSON proof receipt (`pdd.autopilot.receipt.v1` or `pdd.autopilot.receipt.v2`) against commit `abc1234`, confirming a real failure before the fix, real passing commands after the fix with `mocked_only: false`, a v2 `coverage_audit` proving zero missed places and full end-to-end live coverage (plus Prompt Space ancestor proof when `code_space_auto` is set), and a zero-finding `SHIP` verdict from a separate blind reviewer in a different model family. Finally, `ship_check` combines policy, receipt, surface-delta anti-bloat checks, `--ci-green`, `draft_pr_only`, and base/profile modes. Because `origin/main:WORKFLOW.md` sets `mode: observe`, `ship_check` refuses auto-merge with `observe_mode_inbox_only` and prints a sanitized `[SHIP]` Founder Inbox card for a person to merge. **Each shipping gate runs offline and refuses to ship when a required check fails.**

### `check_policy`

**Reads Autopilot policy, North-Star `PRD.md`, and `product/plan.md` budgets strictly from the base ref and verifies schema hygiene, run limits, token budgets, and protected paths against the changed files.**

All policy settings (`workflow_md`, `triage_md`, `prd_md`, and base `product_plan_md`) come exclusively from `base_ref` (via `git show <base>:<path>` in the CLI), never from the working tree. When `PRD.md` or `product/plan.md` is modified in `<base>...<diff_ref>`, the CLI also reads the diff version as `diff_prd_md` / `diff_product_plan_md` and enforces the base token budgets on it before merge. In CLI invocations, missing Git repository or unresolvable refs/files fail closed with `not_git_repo`, `invalid_base_ref`, `invalid_diff_ref`, `git_read_failed`, or `git_diff_failed`.

- An optional base `env` mapping provides environment variables for worker commands. Keys are portable environment names and scalar values are literal strings as read from YAML. A missing map returns `{}`. Reject invalid keys, duplicate keys, embedded NULs, and non-scalar values with `invalid_env`. The reserved names `PDD_AUTOPILOT_PROFILE` and `PDD_AUTOPILOT_LOCAL_ONLY` also cause `invalid_env`, regardless of letter case. Values are never interpolated or evaluated by a shell.
- When `workflow_md` is missing (`null` or omitted), `mode` defaults to `"observe"`, `code_space` defaults to `"on_demand"`, `max_concurrent` defaults to `"auto"`, `draft_pr_only` defaults to `false`, `max_repair_rounds` defaults to `2`, `product_plan_max_tokens` defaults to `6000`, and the effective `protected_paths` list starts with `WORKFLOW.md`, `REVIEW.md`, `PRD.md`, `.pdd/autopilot/**`, `.github/workflows/**`, and `.github/actions/**`.
- When `workflow_md` is present, it must begin with YAML frontmatter delimited by `---` on the first line and a closing `---` (or `...`) line. Missing or unclosed frontmatter adds violation `invalid_workflow_frontmatter`.
- `mode` in frontmatter defaults to `"observe"` when omitted. Only `"observe"` and `"auto"` are valid; any other value adds violation `invalid_mode`.
- `code_space` in frontmatter defaults to `"on_demand"` when omitted. Only `"on_demand"` and `"auto"` are valid (`"always"` is retired); any other value adds violation `invalid_code_space`.
- `max_concurrent` in frontmatter defaults to `"auto"` when omitted. Valid values are `"auto"` or an unsigned integer from `1` to `16`; any other value adds violation `invalid_max_concurrent`.
- `draft_pr_only` in frontmatter defaults to `false` when omitted. Only boolean `true` or `false` is valid; any other value adds violation `invalid_draft_pr_only`.
- `max_repair_rounds` in frontmatter defaults to `2` when omitted. Valid values are unsigned integers from `0` to `5`; any other value adds violation `invalid_max_repair_rounds`.
- `max_turns` in frontmatter, when present, must be a positive integer (`>= 1`); any other value adds violation `invalid_max_turns`.
- `max_cost_usd` in frontmatter, when present, must be a positive finite number (`> 0`); any other value adds violation `invalid_max_cost_usd`.
- `product_plan_max_tokens` in frontmatter defaults to `6000` when omitted. It must be an unsigned positive integer (`>= 1`, ASCII digits only); `0`, signed values (such as `+5` or `-1`), or non-integers add violation `invalid_product_plan_budget`.
- `protected_paths` in frontmatter, when present, accepts an inline YAML list or a block YAML list (both indented and column-0 `- item` entries). Leading `/` or `./` prefixes are stripped, and entries ending in `/` (such as `.github/`) normalize to `<dir>/**` so all files under that directory are protected. An ASCII letter in both cases inside brackets, such as `[sS]` or `[Ss]`, matches either case of that letter. For example, `reports/[aA]*.txt` protects `reports/Archive.txt`, while elsewhere the pattern is case-sensitive. Empty items, non-list values, invalid globs, other bracket expressions, braces, or a leading `!` add violation `invalid_protected_paths`.
- Even when `workflow_md` defines custom `protected_paths` or an empty list, `WORKFLOW.md`, `REVIEW.md`, `PRD.md`, `.pdd/autopilot/**`, `.github/workflows/**`, and `.github/actions/**` are always merged into `protected_paths` so a branch can never self-modify Autopilot policy, North-Star `PRD.md`, or CI workflows without human merge.
- The mandatory protected paths also cover security, authentication, authorization, cryptography, billing, payments, money, Stripe, migrations, Terraform, production AWS infrastructure, and policy files. The six mandatory globs match case-insensitively. For example, `workflow.md`, `prd.md`, and `.GitHub/Workflows/ci.yml` all produce `protected_path_modified`. Custom globs match case-sensitively unless they are also mandatory. Ordinary docs such as `docs/workflows.md` are eligible unless covered by a separately configured protected path. Match the named categories in directory components and file stems, including case variants and category names delimited by hyphens, underscores, or dots. Terraform file suffixes `.tf`, `.tfvars`, `.tf.json`, and `.tfvars.json` are protected. Examples include `src/auth/session.js`, `src/stripe_client.js`, `db/migrations/001.sql`, `infra/network.tf`, `infra/aws/prod/network.yml`, and `.github/workflows/release.yml`. These protections apply even without `WORKFLOW.md` and cannot be removed by an empty custom list. Repositories may extend protection to other names through the base policy.
- The built-in path check also protects any component that begins with `AGENTS.md`, `CLAUDE.md`, `CODEOWNERS`, `Jenkinsfile`, `.gitlab-ci.yml`, or `.gitlab-ci.yaml`, with case ignored. This includes backup names such as `docs/AGENTS.md.orig`. It protects descendants of `.circleci/` and `.buildkite/` at any depth, including case variants. Examples include `.CIRCLECI/config.yml`, `ci/Jenkinsfile`, `infra/settings.tf.json`, and `infra/settings.tfvars.json`.
- When `triage_md` contains the retired label token `needs-beef` (case-insensitive whole word outside longer identifiers), `check_policy` reports `retired_triage_label` with `path: ".pdd/autopilot/triage.md"`. It goes in `warnings` for base `mode: "observe"` and in `violations` otherwise. A warning alone lets an observer continue. Omit `warnings` when empty.
- For `prd_md` (from base) and, when provided, `diff_prd_md` (from diff ref):
  - Estimated token count is `ceil(chars / 4)` (i.e. `(chars + 3) / 4`, where `chars` is Unicode scalar count). `prd_tokens` reports the checked estimated token count (using `diff_prd_md` when provided, otherwise `prd_md`).
  - If a provided `PRD.md` is blank after trimming whitespace, `check_policy` adds violation `empty_prd` with `path: "PRD.md"`.
  - If `prd_tokens` is strictly greater than `4000` and at most `5000`, `check_policy` adds warning `prd_over_soft_budget` with `path: "PRD.md"` (`ok` stays `true` unless other violations exist).
  - If `prd_tokens` exceeds `5000`, `check_policy` adds violation `prd_over_hard_budget` with `path: "PRD.md"` (refuse).
  - If `prd_md` exists on the base ref, `PRD.md` appears in `changed_files`, and `diff_prd_md` is missing (`null` or omitted), `check_policy` adds violation `prd_deleted` with `path: "PRD.md"`.
- For `product_plan_md` (from base) and, when provided, `diff_product_plan_md` (from diff ref):
  - Estimated token count is `ceil(chars / 4)` (i.e. `(chars + 3) / 4`, where `chars` is Unicode scalar count). `product_plan_tokens` reports the checked estimated token count (using `diff_product_plan_md` when provided, otherwise `product_plan_md`).
  - If a provided product plan is blank after trimming whitespace, `check_policy` adds violation `empty_product_plan` with `path: "product/plan.md"`.
  - If the estimated token count exceeds `product_plan_max_tokens`, `check_policy` adds violation `product_plan_over_budget` with `path: "product/plan.md"`. (When base `product/plan.md` is already over budget, the gate stays fail-closed until a human merges a trim.)
  - If `product_plan_md` exists on the base ref, `product/plan.md` appears in `changed_files`, and `diff_product_plan_md` is missing (`null` or omitted — i.e., the diff deletes `product/plan.md`), `check_policy` adds violation `product_plan_deleted` with `path: "product/plan.md"`.
- Every file in `changed_files` matching any effective glob in `protected_paths` adds violation `protected_path_modified` with `path` set to that file.

For example: if `PRD.md` has `6400` characters (`1600` estimated tokens), `check_policy` returns `ok: true` with warning `prd_over_soft_budget`; at `8400` characters (`2100` estimated tokens), it returns `ok: false` with violation `prd_over_hard_budget`.

`ok` is `true` only when `violations` is empty.

### `verify_receipt`

**Verifies a `pdd.autopilot.receipt.v1` or `pdd.autopilot.receipt.v2` JSON proof receipt against the exact `head_sha` before a change can ship.**

In CLI invocations, unreadable or oversized (`> 1 MiB`) receipt files fail closed with `receipt_unreadable`, and malformed JSON fails closed with `invalid_receipt_json` (both carrying `path`).

Every check below appends a violation on failure; `ok` is `true` only when `violations` is empty:

- `schema` is neither `"pdd.autopilot.receipt.v1"` nor `"pdd.autopilot.receipt.v2"` → `invalid_schema`
- `head_sha` input or receipt `head_sha` is missing/blank → `missing_head_sha`
- `head_sha` input or receipt `head_sha` is not `7` to `40` ASCII hex characters → `invalid_head_sha`
- receipt `head_sha` does not match expected `head_sha` (trimmed, case-insensitive) → `stale_head_sha`
- When `schema` is `"pdd.autopilot.receipt.v2"` and either `code_space_auto` is `true` or `prompt_space` is present: `prompt_space` must be an object with `sha` (`7` to `40` ASCII hex characters), `lint` equal to `"passed"`, and non-empty `test_record`; otherwise → `invalid_prompt_space_receipt`. (In CLI invocations, `prompt_space.sha` must also be an ancestor of `head_sha` and `<base>..<prompt_space.sha>` must contain zero implementation code files, else `prompt_space_not_ancestor` or `prompt_space_contains_code`.)
- `repro_before` is missing or invalid → `invalid_repro_before`. Valid forms are:
  - `status: "reproduced"` with non-empty `command` and non-empty `observed_failure`
  - `status: "new_feature"` with non-empty `reason`
  - `status: "credential_escalation"` with non-empty `reason`
- `live_after` is missing → `invalid_live_after`; `live_after.mocked_only` is not boolean `false` → `mocked_only_proof`; `live_after.commands` is empty or contains any entry missing a non-empty `command`, integer `exit_code` equal to `0`, or non-empty `observed_output` → `invalid_live_after`
- When `schema` is `"pdd.autopilot.receipt.v2"`, `coverage_audit` is mandatory (Full-Flow Live Coverage & Missed-Places Audit):
  - `coverage_audit` is missing or missing non-empty `issue_summary`, non-empty `solution_summary`, or non-empty `affected_surfaces` array (each entry requiring non-empty `surface`, boolean `exercised_live`, and non-empty `evidence`) → `invalid_coverage_audit`
  - integer `missed_places` is not `0` → `missed_places_remaining`
  - boolean `full_flow_live` is not `true` → `missing_full_flow_live`
  - any entry in `affected_surfaces` has `exercised_live: false` without a matching entry in `unproved_edges` whose `edge` equals `surface` and carries a non-empty `reason` → `uncovered_surface`
- `blind_review` is missing or fails any independent review requirement:
  - `verdict` is not `"SHIP"` → `review_not_ship`
  - integer `p0` is not `0` or integer `p1` is not `0` → `blocking_findings`
  - `reviewed_sha` is missing, not `7` to `40` ASCII hex characters, or does not match expected `head_sha` (trimmed, case-insensitive) → `stale_review_sha`
  - `builder_session` or `reviewer_session` is missing/blank → `missing_review_session`
  - `reviewer_session` equals `builder_session` (case-insensitive after trim) → `self_review_forbidden`
  - `builder_family` or `reviewer_family` is missing/blank → `missing_model_family`
  - `reviewer_family` equals `builder_family` (case-insensitive after trim) → `same_family_review`
  - When `schema` is `"pdd.autopilot.receipt.v2"`: `zero_missed_places` is not `true` → `review_missed_places_unverified`, and `live_flows_verified` is not `true` → `review_live_flows_unverified`

For example: a v2 receipt with `code_space_auto: true`, valid `prompt_space`, `coverage_audit.missed_places: 0`, `coverage_audit.full_flow_live: true`, all `affected_surfaces` exercised live, and `blind_review.zero_missed_places: true` plus `live_flows_verified: true` passes, while setting `missed_places` to `1` returns `ok: false` with `missed_places_remaining`.

### `ship_check`

**Combines policy and receipt verification, surface-delta anti-bloat check, CI status, draft-only flag, and both mode settings into one fail-closed merge decision.**

```mermaid
flowchart TD
  A["Receive policy, receipt, CI, and mode"] --> B{"Policy, receipt, and surface valid?"}
  B -- No --> N1["Refuse merge with violations"]
  B -- Yes --> C{"Both modes auto and not draft-only?"}
  C -- No --> N2["Refuse auto-merge and emit inbox card"]
  C -- Yes --> D{"CI checks green?"}
  D -- No --> N3["Refuse merge for CI"]
  D -- Yes --> E["Approve merge"]
```

In CLI invocations, `pdd autopilot verify-receipt` and `pdd autopilot ship-check` resolve `HEAD` or `--diff-ref` to its full `40`-character Git commit SHA, so CLI receipts and explicit `--head-sha` values must carry the exact full `40`-character commit SHA. Pure operation calls accept any exact `7` to `40` hex SHA pair.

In CLI invocations, `ship-check` also fails closed before approving merge if `--base` does not resolve to the remote default branch (`refs/remotes/origin/HEAD`, or `origin/main`/`origin/master` when `origin/HEAD` is unset, failing with `untrusted_base_ref`), if `--base` resolves to the same commit as `--diff-ref` (`same_base_and_diff`), or if an explicit `--head-sha` differs from the resolved `40`-character `--diff-ref` commit (`head_sha_diff_mismatch`).

The CLI reads `profile_mode` and `draft_pr_only` from the same resolved operator profile as `pdd autopilot --json`. An unreadable or invalid profile adds `invalid_profile` and blocks shipping. A missing `profile_mode` means `observe`. Only `observe` and `auto` are valid. The returned `mode` is `auto` only if both the base and the operator choose `auto` and neither policy, profile, nor caller sets `draft_pr_only: true`. The CLI uses `observe` when the operator sets `PDD_AUTOPILOT_LOCAL_ONLY=1`.

It evaluates the inputs in this order:

1. Collects all `violations` from `policy_result` and `receipt_result`. If `observed_surface_delta` contains any surface string absent from `declared_surface_delta` (defaulting both to `[]` when omitted), append violation `undeclared_surface`. When either result is unsuccessful, `violations` is non-empty, or the collected violations include `protected_path_modified`, return `ok: false`, `decision: "blocked"`, `code: "gate_failed"`, and omit `inbox_card`. A protected path or undeclared surface always blocks automated merge and deployment, including in dual-opt-in auto mode with green CI and a valid receipt.
2. When either mode is `"observe"` or `draft_pr_only` is `true` (on input or in `policy_result.draft_pr_only`), refuse auto-merge with `ok: false`, `decision: "inbox_only"`, `code: "observe_mode_inbox_only"`, `mode: "observe"`, and set `inbox_card` to a `[SHIP]` Founder Inbox card of at most `10` lines built from sanitized single-line `receipt_result.summary` fields (collapsing control characters and newlines and capping lengths), naming the issue/PR or title, exact `head_sha`, `mode: observe`, proof/review summary, and CI status (`green` when `ci_green` is `true`, `pending` otherwise).
3. When both modes are `"auto"`, `draft_pr_only` is not `true`, and `ci_green` is `false`, add violation `ci_not_green` and return `ok: false`, `decision: "blocked"`, `code: "gate_failed"`.
4. Only when both modes are `"auto"`, `draft_pr_only` is not `true`, `policy_result.ok` is `true`, `receipt_result.ok` is `true`, `violations` is empty, and `ci_green` is `true`, return `ok: true`, `decision: "ship"`, `code: "ship_approved"`, and empty `violations`.

For example: an observed surface `"pdd audit"` when `declared_surface_delta` is `[]` fails with `undeclared_surface`, and `draft_pr_only: true` with both modes `auto` and green CI still refuses auto-merge with `observe_mode_inbox_only`.
