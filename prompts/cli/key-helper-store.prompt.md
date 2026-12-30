---
kind: native-only
reason: Uses macOS Data Protection Keychain team-ID isolation, Windows/Linux OS keystore, Linux TPM 2.0 device probing (/dev/tpmrm0), zeroize memory wiping, and native Ed25519/X25519/HKDF-SHA256/AES-256-GCM cryptography.
---

# Key Helper local keystore and cryptographic primitives

Stores Path A provider logins strictly inside the local OS keystore or a TPM 2.0 sealed container, executes native Ed25519/X25519/HKDF-SHA256/AES-256-GCM pairing cryptography, and wipes every secret buffer from RAM on drop.

Exposing an export API, sharing macOS Keychain groups with routine CLI updates, or leaving plaintext tokens in heap memory or relay payloads would break Path A local custody. Keeping raw credentials inside this native adapter guarantees PDD servers never see a login and prevents unauthenticated relay tampering.

**In short**
- Starts when Key Helper resolves a platform keystore backend, stores or consumes a local provider login internally, seals or opens a ciphertext-only device pairing envelope, or verifies an Ed25519 build-pinning signature.
- Limits: zero export, dump, print, or raw-read APIs; `0700` state dirs and `0600` files; `12`-byte AES-256-GCM nonces; `32`-byte X25519/Ed25519 keys; `6`-digit SAS codes; `/dev/tpmrm0` required when `--tpm` is selected.
- When it says no: fails closed on missing `/dev/tpmrm0` (`tpm_unavailable`), symlinks (`symlink_refused`), low-order X25519 points or tampered envelopes (`pairing_mitm_rejected`), invalid Ed25519 signatures (`signature_invalid`), and AEAD authentication failures (`aead_open_failed`).

![Inputs, outputs and dependencies of cli/key-helper-store](../../.pdd/cards/cli/key-helper-store.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Port bindings

| Function | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `resolve_backend` | `{ platform, require_tpm, tpm_device_path?, team_id? }` | [KeyHelperBackend](../../contracts/key-helper.md#keyhelperbackend) | `tpm_unavailable` | OS platform and `/dev/tpmrm0` device probe |
| `store_secret`, `with_secret_for_direct_dispatch`, `delete_secret` | `{ account_id, provider, secret? }` (wrapped in `Zeroizing`) | `{ stored: bool }` or closure return value without exposing raw secret | `tpm_unavailable`, `symlink_refused`, `keystore_io_error`, `secret_not_found` | OS Keychain, TPM 2.0 sealed container, or isolated test vault |
| `generate_device_identity` | `{ device_id, label, platform }` | Enrolled public keys (Ed25519 + X25519) with private keys saved locally | `keystore_io_error` | Native CSPRNG (`ring`), Ed25519, RFC 7748 X25519 |
| `seal_pairing_envelope`, `open_pairing_envelope` | Device identities, session ID, TTL, secret payload or [PairingEnvelope](../../contracts/key-helper.md#pairingenvelope) | `{ envelope, sas_code }` or `{ sas_code, stored_locally: true }` | `pairing_mitm_rejected`, `signature_invalid`, `aead_open_failed`, `pairing_expired` | Native X25519, SHA-256, HKDF-SHA256, AES-256-GCM, Ed25519, `zeroize` |
| `verify_ed25519_signature` | `{ pubkey_hex, message, signature_hex }` | `{ valid: bool }` | `invalid_key`, `signature_invalid` | Native Ed25519 verifier (`ring`) |

## Dependencies

- [Key Helper CLI](key-helper.prompt.md)
- [Personal build pinning](build-pinning.prompt.md)
- [KeyHelperBackend](../../contracts/key-helper.md#keyhelperbackend)
- [PairingEnvelope](../../contracts/key-helper.md#pairingenvelope)

</details>

## Maya stores a login and pairs a second laptop

Maya runs Key Helper on macOS to store her Codex login. The adapter selects `MacOsDataProtectionKeychain` using Key Helper's dedicated Apple Developer Team ID (`KEY_HELPER_TEAM_ID`) and access group `KEY_HELPER_TEAM_ID.ai.promptdriven.key-helper` with `kSecUseDataProtectionKeychain = true` and `kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly`. Because the main `pdd` CLI is signed under a different Team ID, routine `pdd` updates cannot read her stored login. When Maya pairs her Linux workstation, `seal_pairing_envelope` generates a fresh ephemeral X25519 keypair, computes the domain-separated SHA-256 transcript hash starting with `"pdd-pairing-v1"`, derives a 32-byte AES-256-GCM key and 6-digit SAS code via HKDF-SHA256, encrypts the login inside `Zeroizing` buffers, and signs the transcript hash plus ciphertext tag with her laptop's Ed25519 private key. **Every raw credential buffer is wrapped in `Zeroizing` and wiped on drop, and the adapter exposes zero export or raw-read functions.**

## Platform backends and honest security posture

**Each platform uses its strongest native local boundary and states Windows/Linux user-level keystore limits plainly.**

- **macOS (`MacOsDataProtectionKeychain`)**: configures dedicated compile-time Team ID (`option_env!("KEY_HELPER_TEAM_ID")`, defaulting to `KEY_HELPER_TEAM_ID`, never overridable via runtime env vars), access group `<KEY_HELPER_TEAM_ID>.ai.promptdriven.key-helper`, `kSecUseDataProtectionKeychain = true`, and `kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly`. Returns `security_warning: null`.
- **Windows and Linux (`OsKeystoreBackend`)**: stores logins in the OS user keystore (`0600` private container under `0700` Key Helper home when no desktop keyring daemon is running) and ALWAYS returns the exact warning: `"Warning: On Windows and Linux, any program running as your OS user can read logins stored in the OS keystore. Use --tpm on a headless machine with TPM 2.0 sealing."`.
- **Headless TPM 2.0 (`TpmSealedBackend`)**: selected with `--tpm`. On Linux, verifies `/dev/tpmrm0` is a real character device matching `/dev/tpm*` (never `/dev/null` or regular files, and never a symlink); if absent, fails closed with `tpm_unavailable` without falling back to plaintext or software OS keystore. Seals blobs in the versioned `pdd.tpm-sealed.v1` envelope with integrity verification, `O_NOFOLLOW` reads, ancestor symlink checks, `Zeroizing` master-key buffers, and `0600` atomic writes (`symlink_refused` on symlinks).
- **Ephemeral test backend**: exists strictly for hermetic unit and integration tests using `Zeroizing` memory maps or `0600` temp dirs and still exposes zero export or dump methods.

## Ciphertext-only pairing cryptography

**Every pairing envelope binds sender, recipient, session, ephemeral key, recipient X25519 key, and nonce into one signed authenticated transcript.**

- Compute `transcript_hash = SHA-256("pdd-pairing-v1" || session_id || sender_device_id || recipient_device_id || sender_signing_pubkey || recipient_signing_pubkey || sender_ephemeral_pubkey || recipient_kx_pubkey || nonce)` with length-prefixed canonical framing so fields cannot collide across boundaries.
- Run RFC 7748 X25519 ECDH between sender ephemeral private key and recipient static X25519 public key (rejecting all-zero low-order shared secrets immediately with `pairing_mitm_rejected`).
- Derive `aead_key` (`32` bytes) and `sas_material` (`4` bytes → `u32 % 1_000_000` formatted as zero-padded `6` digits) via HKDF-SHA256 using `transcript_hash` as salt and `"pdd-pairing-v1-keys"` as info.
- Encrypt plaintext with AES-256-GCM using `aead_key`, the random `12`-byte `nonce`, and `transcript_hash` as AAD, producing `ciphertext || 16-byte tag`.
- Sign `SHA-256("pdd-pairing-v1-sig" || transcript_hash || tag)` with the sender's Ed25519 private key to form `sender_signature_b64`.
- On `open_pairing_envelope`: recompute `transcript_hash` from local trusted enrolled public keys and envelope fields, verify `aad_hash_hex` matches in constant time, verify Ed25519 signature before decryption, compute X25519 shared secret and HKDF-SHA256 outputs, authenticate and decrypt AES-256-GCM, and zeroize shared secret, `aead_key`, and decrypted plaintext immediately after saving inside the local keystore.

| What goes wrong | What the person or caller sees | What the adapter does next |
|---|---|---|
| `--tpm` requested without `/dev/tpmrm0` | `tpm_unavailable` diagnostic | Fails closed with zero writes and no fallback. |
| Managed keystore dir or file is a symlink | `symlink_refused` diagnostic | Refuses read or write immediately. |
| Swapped ephemeral or recipient X25519 key, forged sender signing key, or mutated AAD | `pairing_mitm_rejected` or `signature_invalid` | Aborts before decryption and wipes ephemeral buffers. |
| Mutated ciphertext or tag byte | `aead_open_failed` | Rejects envelope, writes nothing to local keystore, wipes key material. |
| Any caller tries to export or dump raw secrets | Compile-time absence of export API + CLI `export_forbidden` | Keeps raw credentials strictly internal and zeroized on drop. |

## Local boundary checks

1. Run `cargo test -p pdd-key-helper` to verify RFC 7748 X25519 official test vectors and cross-interop with `ring::agreement::X25519`, AES-256-GCM round-trip, Ed25519 verification, and every MITM tamper vector.
2. Verify `--tpm` fails closed when `/dev/tpmrm0` is missing and succeeds against a simulated sealed TPM handle in a temp directory with `0600` file permissions and symlink refusal.
3. Verify the macOS backend descriptor emits the dedicated Team ID access group (`kSecUseDataProtectionKeychain = true`, `after_first_unlock_this_device_only`) and the Windows/Linux backend emits the exact security warning string.
