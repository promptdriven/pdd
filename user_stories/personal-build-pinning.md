# Pin approved enclave builds and verify fresh Nitro attestations

As a developer using Day-1 personal Build Pinning, I want Key Helper to refuse any unpinned enclave build, verify fresh AWS Nitro PCR0, nonce, and node-key attestations against my pinned hash, enforce optional team reviewer Ed25519 signatures, and block switching during an active `+48h HOLD`, so that PDD can never silently move my account onto an unapproved build.

## Acceptance criteria

1. **silence-never-approves** Verifying an otherwise valid fresh Nitro attestation when no build hash is pinned returns `decision: "refused"`, `approved: false`, and `error_code: "build_not_pinned"`.
2. **pin-and-verify-approved-build** Pinning a 96-character SHA-384 gateway hash saves it in `build_pin_policy` and verifying a fresh Nitro attestation with matching nonce, PCR0, and target node public key returns `decision: "approved"` and `approved: true`.
3. **reject-pcr0-stale-and-node-key-mismatch** Verification returns `build_hash_mismatch` when PCR0 differs from the pinned hash, `attestation_stale` when the attestation timestamp is `301` seconds old, and `node_pubkey_mismatch` when the target node public key differs.
4. **team-reviewer-attestation-policy** After `require_attestation` registers a 64-character Ed25519 reviewer public key, verifying without a reviewer signature returns `reviewer_attestation_missing`, an invalid signature returns `reviewer_attestation_invalid`, and a verified signature returns `decision: "approved"`.
5. **hold-gate-refuses-switch** An active `+48h HOLD` or missing finalized vote log refuses switching with `decision: "refused"` and `error_code: "active_hold_or_missing_log"`.

## What must not change

- Silence or a missing policy file must never approve a build.
- A failed team reviewer signature check must never overwrite the pinned build policy.

```pdd-boundary
prompts/cli/build-pinning.prompt.md
```
