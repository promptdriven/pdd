# Product decisions for promptdriven/pdd

Autopilot loads this file strictly from `origin/main` before challenging or building any issue. Add one short durable rule whenever a maintainer redirects or closes a pull request, after checking whether a lint rule or test can enforce it directly.

## Surface budget and product taste

1. **Fold capabilities into existing commands and flags over adding new top-level CLI verbs.** Keep the root command table small and cohesive (for example, `#3822` folded headless operation invocation into `#4200` `pdd [run] --call` rather than minting a new top-level verb).
2. **Billing and usage dashboards belong on the web control plane (`promptdriven.ai`), not offline CLI estimators.** Keep the local CLI lean and accurate rather than duplicating hosted billing views (for example, `#4203` -> `#4206`).
3. **Delete dead or redundant code over keeping legacy compatibility shims** unless explicitly required for existing users.

## Verification and safety bar

4. **Prove every pull request on the real compiled binary or live user surface (`BEFORE -> AFTER`).** Reproduce the failure live before editing code, prove the fix live after, and never accept mocked-only proof for CLI, runtime, or UI behavior.
5. **Never touch live deploys, releases, IAM/KMS, Stripe/billing production config, or usage-credit reset controls without explicit human authorization.**

## Non-goals

- Heavy always-on local Autopilot daemons or bundled multi-megabyte terminal multiplexers in `npm install`.
- Silent self-modification of `WORKFLOW.md`, `REVIEW.md`, or `.pdd/autopilot/**` without human merge.
