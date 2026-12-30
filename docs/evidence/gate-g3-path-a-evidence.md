# Gate G3 Evidence — Path A Local-Only Rust Key Helper

**Date:** December 30, 2026
**Branch:** `feat/v1-m2-path-a-key-helper`
**Crate / Binary:** `crates/pdd-key-helper` (`pdd-key-helper`)
**Owner:** Serhan Asad (Milestone 2 / Track M2-A)

## Summary of Gate G3 Pass Criteria

| Criterion | Implementation Surface | Proof / Test | Result |
|---|---|---|---|
| **Zero export command exists** | `crates/pdd-key-helper/src/cli.rs`, `src/store.rs` (`InternalSecretConsumer` strictly `pub(crate)`) | Real binary invocations (`export`, `dump`, `print`, `show-secret`, `reveal`, `get-secret`, `cat`, `read-secret`, `--raw`, `--show-secret`, `--reveal`, `--dump`, `--export`, `--print-secret`, `--plaintext`) exit `2` with `export_forbidden: Key Helper has no export command; logins never leave local custody`; static source audit scans all `crates/pdd-key-helper/src/*.rs` for forbidden export symbols (`g3_zero_export_command_rejected_by_real_binary`, `g3_static_source_audit_confirms_zero_export_api`) | **PASS** |
| **Platform isolation, honest Win/Linux warning, TPM 2.0 fail-closed** | `crates/pdd-key-helper/src/store.rs` (`MacOsDataProtectionKeychain`, `OsKeystoreBackend`, `TpmSealedBackend`, `EphemeralTestBackend`, `zeroize::Zeroizing`) | macOS Data Protection Keychain dedicated Team ID (`KEY_HELPER_TEAM_ID.ai.promptdriven.key-helper`, `kSecUseDataProtectionKeychain = true`, `after_first_unlock_this_device_only`); Windows/Linux emits exact security warning; `--tpm` probes `/dev/tpmrm0` and fails closed with `tpm_unavailable` when absent; atomic `0600` files & symlink refusal verified (`g3_platform_backends_isolation_warning_tpm_and_symlink_refusal`) | **PASS** |
| **Direct local work runs with PDD blocked (`PDD_TELEMETRY=0`)** | `crates/pdd-key-helper/src/offline.rs` | Real binary executed with `PDD_TELEMETRY=0`, `PDD_CLOUD_URL=http://127.0.0.1:1`, `PDD_ACCOUNTS_URL=http://127.0.0.1:1`, `HTTPS_PROXY=http://127.0.0.1:1`: quota table, awake-machine reset visibility, local optimizer, user-controlled auto-switching, manual `--pin`/`--override`, and `payer_switch_refused` guard execute with `telemetry_calls = 0` (`g3_offline_local_work_runs_with_pdd_blocked_and_zero_telemetry`) | **PASS** |
| **Ciphertext-only pairing & MITM rejection** | `crates/pdd-key-helper/src/pairing.rs` (Ed25519 + constant-time RFC 7748 X25519 + SHA-256 `"pdd-pairing-v1"` transcript + HKDF-SHA256 + AES-256-GCM + 6-digit SAS + single-use replay guard) | RFC 7748 Section 5.2 (including 1,000-iteration ladder) & 6.1 vectors + live `ring::agreement::X25519` byte-for-byte interop (`g3_x25519_rfc7748_vectors_and_ring_interop`); full simulated ciphertext-only relay + real CLI pairing round-trip + all 9 MITM/replay/expiry/SAS attack vectors rejected with zero keystore writes (`g3_pairing_ciphertext_only_and_all_mitm_vectors_rejected`) | **PASS** |
| **Day-1 Personal Build Pinning & fresh Nitro attestation** | `crates/pdd-key-helper/src/pinning.rs`, `crates/pdd-accounts/src/cli/policy/key_helper.rs` | Silence refuses with `build_not_pinned`; real COSE_Sign1 Ed25519 Nitro attestation verified for nonce, `<= 300s` clock skew, node receiving pubkey, pinned SHA-384 PCR0, `require-attestation <key>` team reviewer Ed25519 signature over `<component>:<build_hash>`, and `+48h HOLD` gate (`active_hold_or_missing_log`); atomic `0600` policy file verified (`g3_personal_build_pinning_and_fresh_nitro_attestation`, `policy_pin_build_and_require_attestation_work_locally`) | **PASS** |
| **Code-bound property & fuzz invariants** | `crates/pdd-key-helper/tests/gate_g3_e2e.rs` | 250 deterministic single-bit pairing tamper worlds, 250 randomized seat pools proving zero silent payer switches, and 250 randomized attestation/pinning worlds (`g3_formal_property_fuzz_250_worlds`) | **PASS** |

## Prompt Space Verification

- `pdd lint --diff`: `Lint OK: 3 prompts, 2 Stories, 2 tests (0 errors, 0 warnings)`
- `pdd test --no-open path-a-key-helper personal-build-pinning`:
  - `path-a-key-helper`: `4 of 4 criteria · 77/77 checks` — **PASSED**
  - `personal-build-pinning`: `5 of 5 criteria · 31/31 checks` — **PASSED**
  - Total: `9 of 9 criteria · 108/108 checks` — **Exit 0**

## Deliberate-Break Probe

1. Temporarily weakened `verify_enclave_attestation` (allowing unpinned builds) and `open_pairing_envelope` (skipping `aad_hash_hex` constant-time verification).
2. Re-ran `cargo test --locked -p pdd-key-helper`: confirmed `3` tests failed immediately (`g3_personal_build_pinning_and_fresh_nitro_attestation`, `g3_pairing_ciphertext_only_and_all_mitm_vectors_rejected`, `g3_formal_property_fuzz_250_worlds`).
3. Reverted mutations cleanly and re-verified `8/8` Gate `G3` tests pass.

## Honest `Not proved:` Disclosures

- `Not proved: Live macOS Security.framework SecItemAdd/SecItemCopyMatching under signed Apple Developer Team ID binary` (test host is Linux; macOS Data Protection Keychain configuration descriptor, dedicated Team ID access group `KEY_HELPER_TEAM_ID.ai.promptdriven.key-helper`, `kSecUseDataProtectionKeychain = true`, `after_first_unlock_this_device_only`, and encrypted vault isolation are verified, while signed macOS keychain entitlement enforcement requires macOS CI with Apple Developer signing certs).
- `Not proved: Hardware Linux TPM 2.0 chip PCR sealing on physical /dev/tpmrm0` (test host has no physical `/dev/tpmrm0`; real fail-closed absence probing and versioned `pdd.tpm-sealed.v1` sealing against a controlled device path are verified).
- `Not proved: Live AWS Nitro Enclave hardware root certificate chain` (verified with real Ed25519 COSE_Sign1 attestation signatures and full PCR0/nonce/timestamp/node-key/reviewer/HOLD policy verification; live AWS Nitro root CA chain verification binds in Milestone 3 Gate `G1`/`G5b`).
