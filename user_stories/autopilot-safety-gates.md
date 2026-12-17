# Enforce Autopilot policy, proof receipts, and ship gates

As a repository maintainer running Autopilot, I want stateless offline checks for base-branch policy, exact-commit proof receipts, and ship readiness, so that retired triage labels, protected-path edits, stale or self-approved reviews, and `observe`-mode auto-merges fail closed.

## Acceptance criteria

1. **policy-clean-and-drift** `check_policy` passes on clean `origin/main` policy with `src/app.rs` changed, fails with `retired_triage_label` when `.pdd/autopilot/triage.md` mentions `needs-beef`, and fails with `protected_path_modified` when `WORKFLOW.md` or a base-protected file changes.
2. **receipt-valid-exact-sha** `verify_receipt` passes when `pdd.autopilot.receipt.v1` matches commit `abc1234`, records a reproduced failure before the fix and passing live command after the fix, and carries a cross-family independent `SHIP` review with `0` P0 and `0` P1 findings.
3. **receipt-rejects-stale-self-and-p1** `verify_receipt` fails with `stale_head_sha` when the receipt commit differs, fails with `self_review_forbidden` and `same_family_review` when the builder reviews their own commit, and fails with `blocking_findings` when `p1` is `1`.
4. **ship-refuses-observe-mode** `ship_check` in `mode: observe` refuses auto-merge with `ok: false`, `decision: "inbox_only"`, `code: "observe_mode_inbox_only"`, and returns a `[SHIP]` Founder Inbox card naming commit `abc1234`.
5. **ship-auto-requires-all-gates** `ship_check` in `mode: auto` fails with `ci_not_green` when `ci_green` is `false`, and approves merge with `ok: true`, `decision: "ship"`, and `code: "ship_approved"` only when policy, receipt, and CI are all green.

## Rules to check

- Protected paths and base-branch mode always come from `origin/<base>`. Forbidden: approving a pull request that modifies `WORKFLOW.md` or `.pdd/autopilot/**`, or approving auto-merge in `mode: observe`.
- Builders never self-approve receipts. Forbidden: accepting `reviewer_session == builder_session`, `reviewer_family == builder_family`, or any non-zero `p0`/`p1` count.
