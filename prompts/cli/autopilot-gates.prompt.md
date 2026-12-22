# Autopilot safety gates

Checks repository Autopilot policy and product-plan token budget from the base branch, validates exact-commit proof receipts, and decides whether a pull request may auto-merge or wait in the Founder Inbox.

Honor-system workflow rules fail silently when a pull request edits its own policy file, bloats the living product plan past its token budget, reuses a stale proof receipt, or self-approves a change. Three stateless offline checks fail closed on policy drift, product-plan bloat, missing real-surface proof, or unauthorized merges before any merge happens.

**In short**
- Starts when a person or `/autopilot` runs `pdd autopilot check-policy`, `pdd autopilot verify-receipt`, or `pdd autopilot ship-check`.
- Limits: policy files are read strictly from the base ref, `product/plan.md` stays within `product_plan_max_tokens` (default `6000` estimated tokens at `ceil(chars / 4)`), commit SHAs are `7` to `40` hex characters (full `40`-character commit SHA when resolved by Git in CLI runs), receipts use schema `pdd.autopilot.receipt.v1` with `mocked_only: false`, and Founder Inbox `[SHIP]` cards stay within `10` lines with sanitized single-line fields.
- When it says no: returns `ok: false` with exact violation codes (`invalid_workflow_frontmatter`, `invalid_mode`, `invalid_protected_paths`, `invalid_product_plan_budget`, `retired_triage_label`, `empty_product_plan`, `product_plan_over_budget`, `product_plan_deleted`, `protected_path_modified`, `invalid_schema`, `missing_head_sha`, `invalid_head_sha`, `stale_head_sha`, `invalid_repro_before`, `mocked_only_proof`, `invalid_live_after`, `review_not_ship`, `blocking_findings`, `stale_review_sha`, `missing_review_session`, `self_review_forbidden`, `missing_model_family`, `same_family_review`, `ci_not_green`, `head_sha_diff_mismatch`, `same_base_and_diff`, `untrusted_base_ref`, `observe_mode_inbox_only`, or `gate_failed`) and never approves a merge.

<!-- Run pdd draw to insert the prompt card image here. -->

![Inputs, outputs and dependencies of cli/autopilot-gates](../../.pdd/cards/cli/autopilot-gates.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `check_policy` | `{ base_ref: text, diff_ref: text, workflow_md?: text, triage_md?: text, product_plan_md?: text, diff_product_plan_md?: text, changed_files: text[] }` | `{ ok: bool, mode: text, base_ref: text, diff_ref: text, protected_paths: text[], product_plan_max_tokens: int, env: object, product_plan_tokens?: int, violations: { code: text, message: text, path?: text }[], warnings?: { code: text, message: text, path?: text }[] }` | — | — |
| `verify_receipt` | `{ receipt: object, head_sha: text }` | `{ ok: bool, head_sha: text, violations: { code: text, message: text, path?: text }[], summary?: { issue?: text, pr?: text, title?: text, builder_family?: text, reviewer_family?: text, reviewed_sha?: text } }` | — | — |
| `ship_check` | `{ policy_result: object, receipt_result: object, ci_green: bool, profile_mode?: text }` | `{ ok: bool, decision: text, code: text, mode: text, violations: { code: text, message: text, path?: text }[], inbox_card?: text }` | — | — |

</details>

## From base policy to merge decision

Elena finishes a bug fix at commit `abc1234` and runs the three Autopilot safety gates before landing her pull request. First, `check_policy` reads `WORKFLOW.md`, `.pdd/autopilot/triage.md`, and `product/plan.md` from `origin/main`, checks that `product/plan.md` stays within its configured `product_plan_max_tokens` budget, and compares the diff paths against protected globs. Next, `verify_receipt` checks her JSON proof receipt against commit `abc1234`, confirming a real failure before the fix, a real passing command after the fix with `mocked_only: false`, and a zero-finding `SHIP` verdict from a separate blind reviewer in a different model family. Finally, `ship_check` combines the policy result, receipt result, `--ci-green`, and base-branch mode. Because `origin/main:WORKFLOW.md` sets `mode: observe`, `ship_check` refuses auto-merge with `observe_mode_inbox_only` and prints a sanitized `[SHIP]` Founder Inbox card for a person to merge. **Each shipping gate runs offline and refuses to ship when a required check fails.**

### `check_policy`

**Reads Autopilot policy and product-plan budget strictly from the base ref and verifies schema hygiene, token budget, and protected paths against the changed files.**

All policy settings (`workflow_md`, `triage_md`, and base `product_plan_md`) come exclusively from `base_ref` (via `git show <base>:<path>` in the CLI), never from the working tree. When `product/plan.md` is modified in `<base>...<diff_ref>`, the CLI also reads `<diff_ref>:product/plan.md` as `diff_product_plan_md` and enforces the base `product_plan_max_tokens` budget on it before merge. In CLI invocations, missing Git repository or unresolvable refs/files fail closed with `not_git_repo`, `invalid_base_ref`, `invalid_diff_ref`, `git_read_failed`, or `git_diff_failed`.

- An optional base `env` mapping provides environment variables for worker commands. Keys are portable environment names and scalar values are literal strings as read from YAML. A missing map returns `{}`. Reject invalid keys, duplicate keys, embedded NULs, and non-scalar values with `invalid_env`. The reserved names `PDD_AUTOPILOT_PROFILE` and `PDD_AUTOPILOT_LOCAL_ONLY` also cause `invalid_env`, regardless of letter case. Values are never interpolated or evaluated by a shell.
- When `workflow_md` is missing (`null` or omitted), `mode` defaults to `"observe"`, `product_plan_max_tokens` defaults to `6000`, and the effective `protected_paths` list starts with `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/**`, `.github/workflows/**`, and `.github/actions/**`.
- When `workflow_md` is present, it must begin with YAML frontmatter delimited by `---` on the first line and a closing `---` (or `...`) line. Missing or unclosed frontmatter adds violation `invalid_workflow_frontmatter`.
- `mode` in frontmatter defaults to `"observe"` when omitted. Only `"observe"` and `"auto"` are valid; any other value adds violation `invalid_mode`.
- `product_plan_max_tokens` in frontmatter defaults to `6000` when omitted. It must be an unsigned positive integer (`>= 1`, ASCII digits only); `0`, signed values (such as `+5` or `-1`), or non-integers add violation `invalid_product_plan_budget`.
- `protected_paths` in frontmatter, when present, accepts an inline YAML list or a block YAML list (both indented and column-0 `- item` entries). Leading `/` or `./` prefixes are stripped, and entries ending in `/` (such as `.github/`) normalize to `<dir>/**` so all files under that directory are protected. An ASCII letter in both cases inside brackets, such as `[sS]` or `[Ss]`, matches either case of that letter. For example, `reports/[aA]*.txt` protects `reports/Archive.txt`, while elsewhere the pattern is case-sensitive. Empty items, non-list values, invalid globs, other bracket expressions, braces, or a leading `!` add violation `invalid_protected_paths`.
- Even when `workflow_md` defines custom `protected_paths` or an empty list, `WORKFLOW.md`, `REVIEW.md`, `.pdd/autopilot/**`, `.github/workflows/**`, and `.github/actions/**` are always merged into `protected_paths` so a branch can never self-modify Autopilot policy or CI workflows without human merge.
- The mandatory protected paths also cover security, authentication, authorization, cryptography, billing, payments, money, Stripe, migrations, Terraform, production AWS infrastructure, and policy files. The five mandatory globs match case-insensitively. For example, `workflow.md` and `.GitHub/Workflows/ci.yml` both produce `protected_path_modified`. Custom globs match case-sensitively unless they are also mandatory. Ordinary docs such as `docs/workflows.md` are eligible unless covered by a separately configured protected path. Match the named categories in directory components and file stems, including case variants and category names delimited by hyphens, underscores, or dots. Terraform file suffixes `.tf`, `.tfvars`, `.tf.json`, and `.tfvars.json` are protected. Examples include `src/auth/session.js`, `src/stripe_client.js`, `db/migrations/001.sql`, `infra/network.tf`, `infra/aws/prod/network.yml`, and `.github/workflows/release.yml`. These protections apply even without `WORKFLOW.md` and cannot be removed by an empty custom list. Repositories may extend protection to other names through the base policy.
- The built-in path check also protects any component that begins with `AGENTS.md`, `CLAUDE.md`, `CODEOWNERS`, `Jenkinsfile`, `.gitlab-ci.yml`, or `.gitlab-ci.yaml`, with case ignored. This includes backup names such as `docs/AGENTS.md.orig`. It protects descendants of `.circleci/` and `.buildkite/` at any depth, including case variants. Examples include `.CIRCLECI/config.yml`, `ci/Jenkinsfile`, `infra/settings.tf.json`, and `infra/settings.tfvars.json`.
- When `triage_md` contains the retired label token `needs-beef` (case-insensitive whole word outside longer identifiers), `check_policy` reports `retired_triage_label` with `path: ".pdd/autopilot/triage.md"`. It goes in `warnings` for base `mode: "observe"` and in `violations` otherwise. A warning alone lets an observer continue. Omit `warnings` when empty.
- For `product_plan_md` (from base) and, when provided, `diff_product_plan_md` (from diff ref):
  - Estimated token count is `ceil(chars / 4)` (i.e. `(chars + 3) / 4`, where `chars` is Unicode scalar count). `product_plan_tokens` reports the checked estimated token count (using `diff_product_plan_md` when provided, otherwise `product_plan_md`).
  - If a provided product plan is blank after trimming whitespace, `check_policy` adds violation `empty_product_plan` with `path: "product/plan.md"`.
  - If the estimated token count exceeds `product_plan_max_tokens`, `check_policy` adds violation `product_plan_over_budget` with `path: "product/plan.md"`. (When base `product/plan.md` is already over budget, the gate stays fail-closed until a human merges a trim.)
  - If `product_plan_md` exists on the base ref, `product/plan.md` appears in `changed_files`, and `diff_product_plan_md` is missing (`null` or omitted — i.e., the diff deletes `product/plan.md`), `check_policy` adds violation `product_plan_deleted` with `path: "product/plan.md"`.
- Every file in `changed_files` matching any effective glob in `protected_paths` adds violation `protected_path_modified` with `path` set to that file.

For example: if `origin/main:WORKFLOW.md` sets `product_plan_max_tokens: 100` and a pull request updates `product/plan.md` to `500` characters (`125` estimated tokens), `check_policy` reports `product_plan_over_budget` for `product/plan.md`.

`ok` is `true` only when `violations` is empty.

### `verify_receipt`

**Verifies a `pdd.autopilot.receipt.v1` JSON proof receipt against the exact `head_sha` before a change can ship.**

In CLI invocations, unreadable or oversized (`> 1 MiB`) receipt files fail closed with `receipt_unreadable`, and malformed JSON fails closed with `invalid_receipt_json` (both carrying `path`).

Every check below appends a violation on failure; `ok` is `true` only when `violations` is empty:

- `schema` is not `"pdd.autopilot.receipt.v1"` → `invalid_schema`
- `head_sha` input or receipt `head_sha` is missing/blank → `missing_head_sha`
- `head_sha` input or receipt `head_sha` is not `7` to `40` ASCII hex characters → `invalid_head_sha`
- receipt `head_sha` does not match expected `head_sha` (trimmed, case-insensitive) → `stale_head_sha`
- `repro_before` is missing or invalid → `invalid_repro_before`. Valid forms are:
  - `status: "reproduced"` with non-empty `command` and non-empty `observed_failure`
  - `status: "new_feature"` with non-empty `reason`
  - `status: "credential_escalation"` with non-empty `reason`
- `live_after` is missing → `invalid_live_after`; `live_after.mocked_only` is not boolean `false` → `mocked_only_proof`; `live_after.commands` is empty or contains any entry missing a non-empty `command`, integer `exit_code` equal to `0`, or non-empty `observed_output` → `invalid_live_after`
- `blind_review` is missing or fails any independent review requirement:
  - `verdict` is not `"SHIP"` → `review_not_ship`
  - integer `p0` is not `0` or integer `p1` is not `0` → `blocking_findings`
  - `reviewed_sha` is missing, not `7` to `40` ASCII hex characters, or does not match expected `head_sha` (trimmed, case-insensitive) → `stale_review_sha`
  - `builder_session` or `reviewer_session` is missing/blank → `missing_review_session`
  - `reviewer_session` equals `builder_session` (case-insensitive after trim) → `self_review_forbidden`
  - `builder_family` or `reviewer_family` is missing/blank → `missing_model_family`
  - `reviewer_family` equals `builder_family` (case-insensitive after trim) → `same_family_review`

For example: a receipt with `head_sha: "abc1234"`, `live_after.mocked_only: false`, `blind_review.reviewed_sha: "abc1234"`, `p0: 0`, `p1: 0`, `builder_family: "google"`, `reviewer_family: "anthropic"`, `builder_session: "w1"`, and `reviewer_session: "r1"` passes, while changing `p1` to `1` returns `ok: false` with `blocking_findings`.

### `ship_check`

**Combines policy and receipt verification, CI status, and both mode settings into one fail-closed merge decision.**

```mermaid
flowchart TD
  A["Receive policy, receipt, CI, and mode"] --> B{"Policy and receipt valid?"}
  B -- No --> N1["Refuse merge with violations"]
  B -- Yes --> C{"Both modes are auto?"}
  C -- No --> N2["Refuse auto-merge and emit inbox card"]
  C -- Yes --> D{"CI checks green?"}
  D -- No --> N3["Refuse merge for CI"]
  D -- Yes --> E["Approve merge"]
```

In CLI invocations, `pdd autopilot verify-receipt` and `pdd autopilot ship-check` resolve `HEAD` or `--diff-ref` to its full `40`-character Git commit SHA, so CLI receipts and explicit `--head-sha` values must carry the exact full `40`-character commit SHA. Pure operation calls accept any exact `7` to `40` hex SHA pair.

In CLI invocations, `ship-check` also fails closed before approving merge if `--base` does not resolve to the remote default branch (`refs/remotes/origin/HEAD`, or `origin/main`/`origin/master` when `origin/HEAD` is unset, failing with `untrusted_base_ref`), if `--base` resolves to the same commit as `--diff-ref` (`same_base_and_diff`), or if an explicit `--head-sha` differs from the resolved `40`-character `--diff-ref` commit (`head_sha_diff_mismatch`).

The CLI reads `profile_mode` from the same resolved operator profile as `pdd autopilot --json`. An unreadable or invalid profile adds `invalid_profile` and blocks shipping. A missing `profile_mode` means `observe`. Only `observe` and `auto` are valid. The returned `mode` is `auto` only if both the base and the operator choose `auto`. The CLI uses `observe` when the operator sets `PDD_AUTOPILOT_LOCAL_ONLY=1`.

It evaluates the inputs in this order:

1. Collects all `violations` from `policy_result` and `receipt_result`. When either result is unsuccessful, or the collected violations include `protected_path_modified`, it returns `ok: false`, `decision: "blocked"`, `code: "gate_failed"`, and omits `inbox_card`. A protected path always blocks automated merge and deployment, including in dual-opt-in auto mode with green CI and a valid receipt.
2. When either mode is `"observe"`, it refuses auto-merge with `ok: false`, `decision: "inbox_only"`, `code: "observe_mode_inbox_only"`, and sets `inbox_card` to a `[SHIP]` Founder Inbox card of at most `10` lines built from sanitized single-line `receipt_result.summary` fields (collapsing control characters and newlines and capping lengths), naming the issue/PR or title, exact `head_sha`, `mode: observe`, proof/review summary, and CI status (`green` when `ci_green` is `true`, `pending` otherwise).
3. When both modes are `"auto"` and `ci_green` is `false`, it adds violation `ci_not_green` and returns `ok: false`, `decision: "blocked"`, `code: "gate_failed"`.
4. Only when both modes are `"auto"`, `policy_result.ok` is `true`, `receipt_result.ok` is `true`, and `ci_green` is `true`, does it return `ok: true`, `decision: "ship"`, `code: "ship_approved"`, and empty `violations`.

For example, a base and profile both set to `auto` with passing policy, receipt, and CI return `{ ok: true, decision: "ship", code: "ship_approved" }`. An operator who keeps `profile_mode: "observe"` receives a `[SHIP]` card for the same commit.
