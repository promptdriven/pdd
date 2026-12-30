# Personal build pinning and Nitro attestation verification

Pins a user's explicitly approved Path B gateway or Key Helper image hash on the local machine, optionally enforces a team reviewer Ed25519 attestation policy, and verifies fresh AWS Nitro enclave attestations before any token can be sent to a pod node.

Without local Build Pinning, a compromised release channel or rolling deploy could silently move a user onto an unreviewed enclave build, or a stale or replayed attestation could route tokens to an attacker's receiving key. Requiring explicit user approval and fresh cryptographic binding ensures silence never approves a build.

**In short**
- Starts when a user pins a build (`pin_build`), registers a team reviewer key (`require_attestation`), or Key Helper checks a fresh AWS Nitro attestation before sending a token (`verify_enclave_attestation`).
- Limits: build hashes must be `64`-char SHA-256 or `96`-char SHA-384 hex; reviewer keys must be `64`-char Ed25519 hex; attestation clock skew must be at most `300` seconds; silence always refuses (`build_not_pinned`).
- When it says no: rejects bad components (`invalid_component`), bad hashes (`invalid_build_hash`), bad reviewer keys (`invalid_reviewer_key`), missing or invalid reviewer signatures (`reviewer_attestation_missing`, `reviewer_attestation_invalid`), and returns refused attestation decisions (`attestation_signature_invalid`, `nonce_mismatch`, `attestation_stale`, `node_pubkey_mismatch`, `build_not_pinned`, `build_hash_mismatch`, `active_hold_or_missing_log`).

![Inputs, outputs and dependencies of cli/build-pinning](../../.pdd/cards/cli/build-pinning.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Interface

| Operation | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `pin_build` | `{ component?: text, build_hash: text, note?: text, reviewer_pubkey_hex?: text, reviewer_signature_hex?: text }` | `{ component: text, pinned_build: { build_hash: text, hash_alg: text, pinned_at: text, note: text? }, policy: [BuildPinPolicy](../../contracts/key-helper.md#buildpinpolicy) }` | `invalid_component`, `invalid_build_hash`, `reviewer_attestation_missing`, `reviewer_attestation_invalid` | `pin_store.read`, `pin_store.write`, `clock.now`, `crypto.verify_ed25519` |
| `require_attestation` | `{ reviewer_pubkey_hex: text }` | `{ added: bool, reviewer_pubkey_hex: text, required_reviewer_pubkeys: text[] }` | `invalid_reviewer_key` | `pin_store.read`, `pin_store.write`, `clock.now` |
| `verify_enclave_attestation` | `{ component?: text, challenge_nonce: text, attested_nonce: text, attested_timestamp_s: int, now_s?: int, pcr0_hash: text, attested_node_pubkey_hex: text, target_node_pubkey_hex: text, document_signature_valid?: bool, reviewer_pubkey_hex?: text, reviewer_signature_hex?: text, hold_state?: text, switching_to_new_build?: bool }` | [NitroAttestationCheck](../../contracts/key-helper.md#nitroattestationcheck) | — | `pin_store.read`, `clock.now`, `crypto.verify_ed25519` |

## Shared state

- `build_pin_policy` — `r/w` — [BuildPinPolicy](../../contracts/key-helper.md#buildpinpolicy)

## External ports

- `pin_store.read` takes `{}` and returns the current [BuildPinPolicy](../../contracts/key-helper.md#buildpinpolicy) object or `null` when no policy file exists yet.
- `pin_store.write` takes `{ policy }` and persists [BuildPinPolicy](../../contracts/key-helper.md#buildpinpolicy) atomically with Unix mode `0600`.
- `clock.now` takes `{}` and returns `{ now: text, epoch_s?: int }` (RFC 3339 UTC timestamp and optional whole-second Unix time).
- `crypto.verify_ed25519` takes `{ pubkey_hex: text, message: text, signature_hex: text }` and returns `{ valid: bool }`.

## Dependencies

- [BuildPinPolicy](../../contracts/key-helper.md#buildpinpolicy)
- [NitroAttestationCheck](../../contracts/key-helper.md#nitroattestationcheck)

</details>

## Maya pins an enclave build and verifies a fresh Nitro attestation

Maya installs Key Helper on Day 1 before opting into Path B. Before she pins any hash, a gateway presents a valid AWS Nitro attestation; `verify_enclave_attestation` refuses it with `build_not_pinned` because silence never approves a build. Maya inspects the reproducible release build and runs `pin_build` with its 96-character SHA-384 PCR0 digest. Next, her team security lead registers a 64-character Ed25519 reviewer key via `require_attestation`. When Key Helper connects to a pod node, it sends a fresh single-use nonce and calls `verify_enclave_attestation`: only when the Nitro document signature is valid, the nonce matches within `300` seconds, the attested node receiving key matches the target node, the PCR0 equals Maya's pinned hash, the team reviewer's Ed25519 signature verifies over `"gateway:<pcr0_hash>"`, and no `+48h HOLD` is active does Key Helper approve the node.

## Pinning approved builds and team reviewer keys

### `pin_build`

Records the user's explicit build hash approval for `gateway` or `key_helper` in [BuildPinPolicy](../../contracts/key-helper.md#buildpinpolicy) and returns `{ component, pinned_build, policy }`.

**A build hash is pinned only when valid and, if team reviewer keys are configured, backed by a verified Ed25519 signature from a configured reviewer.**

- Default `component` to `"gateway"` when omitted or `null`. Accept only `"gateway"` or `"key_helper"`.
- Trim and lowercase `build_hash`. Accept exactly `64` hex characters (`hash_alg: "sha256"`) or `96` hex characters (`hash_alg: "sha384"`).
- Read the existing policy via `pin_store.read`. When absent or `null`, start from `{ schema_version: "pdd.build-pinning.v1", pinned_builds: {}, required_reviewer_pubkeys: [], enforce_hold_gate: true, updated_at: null }`.
- When `required_reviewer_pubkeys` is non-empty:
  - Require non-blank `reviewer_pubkey_hex` (trimmed, lowercased) present in `required_reviewer_pubkeys` and non-blank `reviewer_signature_hex` (trimmed, lowercased).
  - Call `crypto.verify_ed25519` with `{ pubkey_hex, message: "<component>:<build_hash>", signature_hex }`. Require `{ valid: true }`.
- Read current RFC 3339 timestamp from `clock.now`, save `pinned_builds[component] = { build_hash, hash_alg, pinned_at, note }` (with `note` trimmed or `null`), update `updated_at`, write atomically via `pin_store.write`, and return `{ component, pinned_build, policy }`.

It says no when:

- `component` is neither `"gateway"` nor `"key_helper"` → `invalid_component`
- `build_hash` is empty or not `64` or `96` hex characters → `invalid_build_hash`
- `required_reviewer_pubkeys` is non-empty and `reviewer_pubkey_hex` is missing, not in the configured list, or `reviewer_signature_hex` is missing → `reviewer_attestation_missing`
- `crypto.verify_ed25519` does not return `valid: true` for `"<component>:<build_hash>"` → `reviewer_attestation_invalid`

For example: pinning a `96`-char SHA-384 hash for `"gateway"` after registering reviewer key `aa...aa` without supplying a signature fails with `reviewer_attestation_missing` and makes `0` calls to `pin_store.write`.

### `require_attestation`

Registers one Ed25519 team reviewer public key in `required_reviewer_pubkeys` and returns `{ added, reviewer_pubkey_hex, required_reviewer_pubkeys }`.

**Once at least one reviewer key is registered, neither pinning a new build nor approving an enclave attestation can proceed without a verified reviewer signature.**

- Trim and lowercase `reviewer_pubkey_hex`. Require exact `64` hexadecimal characters (`32` bytes).
- Load current policy via `pin_store.read` (initializing the default policy when absent). If the normalized key is already present, set `added: false`; otherwise insert it, sort `required_reviewer_pubkeys` lexicographically, update `updated_at` from `clock.now`, and save via `pin_store.write` with `added: true`.

It says no when:

- `reviewer_pubkey_hex` is empty or not `64` hexadecimal characters → `invalid_reviewer_key`

For example: passing `"not-hex"` returns `invalid_reviewer_key` with `0` writes to `pin_store.write`.

## Verifying fresh AWS Nitro attestations

### `verify_enclave_attestation`

Evaluates a fresh AWS Nitro enclave attestation against local [BuildPinPolicy](../../contracts/key-helper.md#buildpinpolicy) and returns a [NitroAttestationCheck](../../contracts/key-helper.md#nitroattestationcheck).

**Silence never approves a build: every check runs in strict top-to-bottom order and fails closed on any unpinned build, mismatched PCR0, stale or mismatched nonce, swapped node key, missing team reviewer signature, or active `+48h HOLD`.**

```mermaid
flowchart TD
  start["Fresh Nitro attestation received"] --> sig{"Document signature and nonce valid?"}
  sig -- "No" --> ref1["Refuse attestation"]
  sig -- "Yes" --> time{"Timestamp within skew and node key matches?"}
  time -- "No" --> ref2["Refuse stale or wrong node"]
  time -- "Yes" --> pin{"Component pinned and PCR0 matches?"}
  pin -- "No" --> ref3["Refuse unpinned or mismatched build"]
  pin -- "Yes" --> rev{"Team reviewer policy satisfied?"}
  rev -- "No" --> ref4["Refuse missing or bad reviewer sig"]
  rev -- "Yes" --> hold{"No active hold or missing log?"}
  hold -- "No" --> ref5["Refuse switch during hold"]
  hold -- "Yes" --> ok["Approve attested node"]
```

Default `component` to `"gateway"` when omitted or `null`. Normalize `pcr0_hash`, `attested_node_pubkey_hex`, and `target_node_pubkey_hex` by trimming and lowercasing. Resolve `current_s` from `now_s` when provided, otherwise from `clock.now` (converting ISO-8601 `now` or reading `epoch_s`). Read the saved policy via `pin_store.read` and let `pinned_build_hash` be `policy.pinned_builds[component].build_hash` (or `null` when absent).

Evaluate every check in exact top-to-bottom order and return `{ component, pcr0_hash, pinned_build_hash, decision: "refused", approved: false, error_code, reason }` at the first failure:

| # | Condition | `error_code` |
|---|---|---|
| 1 | `component` is not `"gateway"` or `"key_helper"` | `invalid_component` |
| 2 | `document_signature_valid` is not `true` | `attestation_signature_invalid` |
| 3 | `challenge_nonce` or `attested_nonce` is empty/whitespace, or `challenge_nonce != attested_nonce` | `nonce_mismatch` |
| 4 | `attested_timestamp_s <= 0` or `abs(current_s - attested_timestamp_s) > 300` | `attestation_stale` |
| 5 | `attested_node_pubkey_hex` or `target_node_pubkey_hex` is not `64` hex chars, or they differ | `node_pubkey_mismatch` |
| 6 | `pinned_build_hash` is `null` or empty (no build pinned for `component`) | `build_not_pinned` |
| 7 | `pcr0_hash` is not `64` or `96` hex chars, or `pcr0_hash != pinned_build_hash` | `build_hash_mismatch` |
| 8 | `policy.required_reviewer_pubkeys` is non-empty and (`reviewer_pubkey_hex` is missing or not in `required_reviewer_pubkeys`, or `reviewer_signature_hex` is missing) | `reviewer_attestation_missing` |
| 9 | `policy.required_reviewer_pubkeys` is non-empty and `crypto.verify_ed25519` over `"<component>:<pcr0_hash>"` does not return `{ valid: true }` | `reviewer_attestation_invalid` |
| 10 | `policy.enforce_hold_gate` is not `false` and (`hold_state` is `"active_hold"` or `"missing_log"`, or (`switching_to_new_build` is `true` and `hold_state != "clear"`)) | `active_hold_or_missing_log` |

When all ten checks pass, return `{ component, pcr0_hash, pinned_build_hash, decision: "approved", approved: true, error_code: null, reason: "Fresh Nitro attestation verified against pinned build." }`.

For example: with `now_s: 1735600000`, an attestation timestamp of `1735599699` (`301` seconds old) returns `decision: "refused"` with `error_code: "attestation_stale"`, whereas `1735599700` (`300` seconds old) passes the freshness check.
