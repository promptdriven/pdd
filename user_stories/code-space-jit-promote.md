# Promote prompts to verified real code

As a developer promoting warm prompts to real code, I want approval-gated hints, multi-language targets with ownership headers, and strict Story admission, so that broken or unapproved code never activates.

## Acceptance criteria

1. **surface-hint-without-silent-spend** An eligible compile hint for "prompts/hanoi.prompt.md" with 3 qualifying runs, matching digests, and a future expiry surfaces "Ready to promote: prompts/hanoi.prompt.md -> real code" with action "surface-pending" and reason "approval-required" without spending unapproved provider budget.
2. **reject-stale-or-expired-hints** Stale source digests return "stale-hint", expired timestamps return "hint-expired", and hints with 2 qualifying runs return "insufficient-runs", all with action "skip" and no pending message.
3. **plan-multilang-targets-with-headers** Explicit `pdd jit promote` plans JS "src/hanoi.mjs" with "// Prompt: prompts/hanoi.prompt.md", Python "src/orders.py" with "# Prompt: prompts/orders.prompt.md", and Rust "src/payments.rs" with "// Prompt: prompts/billing/payments.prompt.md", each registered under its prompt path key.
4. **admit-partial-check-story-without-no-vectors** Promoted code for "prompts/hanoi.prompt.md" that passes Story tests using partial "/stdout" checks and parity activates as "ready" on "real-code" and saves its local freshness record.
5. **failed-promotion-never-activates-broken-code** Promoted code with a failing Story check, a parity mismatch, or a missing ownership header stays in "prompt-only" on "hosted-interpreter" with no saved record and exact step failure detail.
6. **six-stage-e2e-verifies-js-python-rust** Six-stage promotion checks pass clean JS, Python, and Rust runs with 0 warm AI calls, 0 stale-code runs, and 0 timeout double executions, and flag exact failed stages when any invariant breaks.

## Rules to check

- Eligible hints without explicit `pdd jit promote` or opt-in auto-promote never trigger promotion automatically. Forbidden: returning action "promote" when both flags are false.
- Failed Story checks, parity mismatches, or missing ownership headers never activate promoted code. Forbidden: returning state "ready", route "real-code", or a non-null freshness record on refusal.
