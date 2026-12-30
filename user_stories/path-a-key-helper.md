# Keep logins local in Path A Key Helper

As a Path A developer who never wants provider logins uploaded to PDD servers, I want `key-helper` to reject every export attempt, surface honest OS keystore warnings or fail-closed TPM sealing, run local quota and payer-safe selection offline with `PDD_TELEMETRY=0`, and reject tampered or replayed device pairing envelopes, so that my logins stay strictly under local custody.

## Acceptance criteria

1. **zero-export-refusal** `key-helper export` and `key-helper status --raw` exit with code `2`, write `export_forbidden: Key Helper has no export command; logins never leave local custody` to stderr, and make `0` keystore, relay, or telemetry calls.
2. **platform-isolation-and-warning** macOS `key-helper status --json` selects `macos_data_protection_keychain` with `KEY_HELPER_TEAM_ID.ai.promptdriven.key-helper` and null warning; Linux `key-helper store` emits the Windows/Linux OS keystore warning without leaking the stdin secret; `--tpm` fails closed with `tpm_unavailable` when `/dev/tpmrm0` is unavailable.
3. **offline-local-optimizer-and-payer-guard** With `PDD_TELEMETRY=0` and `0` telemetry or relay calls, `key-helper quota --json` reports local awake-machine reset visibility, `key-helper select` chooses the healthiest ready same-payer seat `personal-backup`, and refuses a silent switch from `personal_subscription` to `paid_api` with `payer_switch_refused`.
4. **pairing-ciphertext-and-mitm-rejection** `key-helper pair-seal` sends a ciphertext-only envelope with zero raw secret bytes; `key-helper pair-open` refuses a tampered MITM envelope (`pairing_mitm_rejected`) and mismatched SAS (`pairing_sas_mismatch`) with `0` keystore writes, stores an authentic envelope with matching SAS `482913` without printing the secret, and rejects replaying the consumed session (`pairing_replay_rejected`).

## What must not change

- Raw provider secrets passed via stdin or decrypted during pairing must never appear in stdout, stderr, relay payloads, or non-secret local seat records.
- Direct local quota and seat-selection commands must never emit telemetry or contact PDD servers when `PDD_TELEMETRY=0`.

```pdd-boundary
prompts/cli/key-helper.prompt.md
```
