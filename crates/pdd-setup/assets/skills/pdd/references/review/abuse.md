# Abuse and adversary review checklist (`abuse`)

Check prompts that touch ports, auth/trust, money/pricing, security, or `kind: native-only` boundaries for exploitable loopholes.

## What to flag

1. **Arbitrage and relabeling loopholes:** Splitting, reordering, replaying, rounding, negative or zero amounts, currency or unit confusion, or relabeling inputs to evade caps, fees, quotas, discounts, or idempotency.
2. **Caller-trusted auth, identity, or clocks:** Accepting caller-supplied roles, tenant IDs, timestamps, signatures, or override flags without trusted port verification, or failing open when credentials expire or are missing.
3. **Injection, coercion, and path or encoding tricks:** Symlink traversal, `.git` or case-sensitivity bypasses, command, SQL, header, or template injection, control characters, or type coercion (`"0"`, `null`, `NaN`, arrays) defeating a guard.
4. **Cross-tenant or secret leaks:** Exposing another tenant data, leaking tokens or credentials in errors or logs, or mutating shared state before rejecting an unauthorized call.
5. **Caller-chosen randomness:** Draws, shuffles, tokens, or generated IDs come from a caller-supplied seed or nonce instead of an injected `rng.*` port, or a caller nonce changes the outcome instead of only deduplicating a retry.
6. **Unbounded binary, stream, or variant payloads:** A binary or streamed field has no declared media type, encoding, and byte or chunk cap, or a discriminated `oneOf` lets a caller pick a variant by its tag without that variant's own checks.

## Reporting rules

- Report only concrete, exploitable flaws grounded in an exact verbatim quote from the target file.
- **Executable test idea required:** Every `abuse` finding MUST include a concrete `test_idea` naming the exact adversarial input or call sequence and the expected refusal or invariant so `pdd prove` or a regression test can run it directly.
- Skip generic security advice that does not expose a concrete bug in the quoted rule.
