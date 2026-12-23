# Decide issues against the North-Star PRD and enforce v2 proof gates

As a repository maintainer using Autopilot with a North-Star `PRD.md`, I want triage citations, three-option escalations, private-name privacy, `PRD.md` token budgets, and v2 Full-Flow Live Coverage receipts checked in code, so that Autopilot adapts routine work silently and never escalates or ships unverified changes.

## Acceptance criteria

1. **exact-prd-quote-required** `validate_decision` accepts an exact verbatim `PRD.md` quote and fails with `invalid_prd_quote` when a quote does not appear verbatim in `prd_md`.
2. **needs-person-requires-conflict-and-abc** `validate_decision` rejects `needs-person` without a conflicting `PRD.md` quote or without all three `A`, `B`, `C` options while setting `retry_other_family: true`, and `render_card` renders a valid conflict into a `[DECIDE]` card of at most 10 lines ending with the `A, B or C` reply prompt.
3. **adapted-surface-builds-without-nag** An aligned enhancement with `adapted: true`, `surface_delta: []`, and `ask: null` passes `validate_decision` with zero human pings, while a retired label `"paused-design"` fails with `invalid_verdict`.
4. **bug-requires-promise-and-repro** A `ready` decision with `kind: "bug"` fails with `missing_bug_repro` when `repro` is absent and passes when `repro` and evidence are supplied.
5. **private-name-leak-blocked** On a public repository with alias map `{"cloud-platform": "example-org/private-service"}`, mentioning `"example-org/private-service"` in a decision or `[DECIDE]` card fails with `private_name_leak`.
6. **prd-budget-and-receipt-v2** `check_policy` warns with `prd_over_soft_budget` above 4000 tokens, fails with `prd_over_hard_budget` above 5000 tokens, protects `PRD.md`, and rejects `code_space: "always"` with `invalid_code_space`; `verify_receipt` enforces `pdd.autopilot.receipt.v2` `prompt_space` and `coverage_audit` (`missed_places: 0`, `full_flow_live: true`), and `ship_check` refuses undeclared surfaces with `undeclared_surface` and refuses auto-merge when `draft_pr_only` is `true`.

## Rules to check

- Escalations and public-repo text are verified in code. Forbidden: accepting fabricated `PRD.md` quotes, leaking mapped private repo names, or approving v2 receipts with missed places or unverified live flows.
