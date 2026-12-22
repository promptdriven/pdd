# Enforce Autopilot policy, product-plan budget, proof receipts, and ship gates

As a repository maintainer running Autopilot, I want stateless offline checks for base-branch policy, product-plan token budget, exact-commit proof receipts, and ship readiness, so that retired triage labels, bloated product plans, protected-path edits, stale or self-approved reviews, and `observe`-mode auto-merges fail closed.

## Acceptance criteria

1. **policy-clean-and-drift** `pdd autopilot check-policy` passes on clean `origin/main` policy with `product/plan.md` within budget and `src/app.rs` and `docs/workflows.md` changed. A `needs-beef` triage rule reports `retired_triage_label` as a warning in `observe` and fails in `auto`. It fails with `product_plan_over_budget` when the plan exceeds `product_plan_max_tokens`, with `product_plan_deleted` when a diff deletes it, and with `protected_path_modified` for protected files, including `workflow.md`, `.GitHub/Workflows/ci.yml` and `reports/Archive.txt` protected by `reports/[aA]*.txt`. It refuses malformed pairs such as `[ab]` with `invalid_protected_paths`.
2. **receipt-valid-exact-sha** `verify_receipt` passes when `pdd.autopilot.receipt.v1` matches commit `abc1234`, records a reproduced failure before the fix and passing live command after the fix, and carries a cross-family independent `SHIP` review with `0` P0 and `0` P1 findings.
3. **receipt-rejects-stale-self-and-p1** `verify_receipt` fails with `stale_head_sha` when the receipt commit differs, fails with `self_review_forbidden` and `same_family_review` when the builder reviews their own commit, and fails with `blocking_findings` when `p1` is `1`.
4. **ship-refuses-observe-mode** When either the base or the personal profile uses `mode: observe`, `ship_check` refuses auto-merge with `ok: false`, `decision: "inbox_only"`, `code: "observe_mode_inbox_only"`, and returns a `[SHIP]` Founder Inbox card naming commit `abc1234`.
5. **ship-auto-requires-all-gates** When both modes are `auto`, `ship_check` fails with `ci_not_green` when `ci_green` is `false`, and approves merge with `ok: true`, `decision: "ship"`, and `code: "ship_approved"` only when policy, receipt, and CI are all green. Edits to built-in protected paths return "blocked" with `protected_path_modified` even with auto mode, a valid receipt, and green CI. This applies to auth, Stripe, migrations, Terraform and production AWS files, CI workflows, and agent-control or CI policy files such as `docs/AGENTS.md.orig`, `.CIRCLECI/config.yml`, and `ci/Jenkinsfile`.

6. **worker-emergency-guard** `pdd autopilot preflight` checks space after reclaiming a retired clean pushed worktree. With `5000000000` bytes free it returns "ready" and on a busy host limits concurrency to `1`. At `2000000000` bytes or lower it returns "emergency_disk_low" without starting a worker.

## Rules to check

- Protected paths, product-plan token budget, and base-branch mode always come from `origin/<base>`. Forbidden: approving a pull request that bloats `product/plan.md` over budget, modifies `WORKFLOW.md` or `.pdd/autopilot/**`, or approves auto-merge in `mode: observe`.
- Builders never self-approve receipts. Forbidden: accepting `reviewer_session == builder_session`, `reviewer_family == builder_family`, or any non-zero `p0`/`p1` count.
