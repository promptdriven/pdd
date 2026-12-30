# Path A Key Helper, encrypted pairing, and personal build pinning

Owner: key-helper

## Entity map

```mermaid
erDiagram
    KeyHelperBackend {
        string backend_kind PK "macos_data_protection_keychain os_keystore tpm_sealed ephemeral_test"
        string platform "macos windows linux"
        bool export_supported "always false"
    }
    LocalSeatQuota {
        string account_id PK "local seat identifier"
        string provider "codex claude agy"
        string label "sanitized local seat label"
        string payer_kind "personal_subscription paid_api org_seat"
        string status "ready cooling paused reauth_required"
    }
    BuildPinPolicy {
        string schema_version PK "pdd.build-pinning.v1"
        bool enforce_hold_gate "blocks switch on active hold or missing log"
        string updated_at "RFC 3339 UTC timestamp"
    }
    PairingEnvelope {
        string session_id PK "single-use pairing session UUID"
        string sender_device_id "enrolled sender device ID"
        string recipient_device_id "enrolled recipient device ID"
        string aad_hash_hex "SHA-256 hex transcript binding"
    }
    NitroAttestationCheck {
        string component "gateway key_helper"
        string pcr0_hash "attested enclave image hash"
        string decision "approved refused"
        string error_code "nullable refusal code"
    }

    KeyHelperBackend ||--o{ LocalSeatQuota : "protects locally"
    KeyHelperBackend ||--o{ PairingEnvelope : "seals and opens"
    LocalSeatQuota ||..o{ PairingEnvelope : "paired across devices"
    BuildPinPolicy ||--o{ NitroAttestationCheck : "governs verification"
```

## Records

### KeyHelperBackend

Writer: [key-helper-store](../prompts/cli/key-helper-store.prompt.md). Local credential custody backend resolved for the current machine; PDD servers never receive stored logins and no export capability exists.

| Field | Type | Req | Rules |
|---|---|---|---|
| backend_kind | text | yes | One of `macos_data_protection_keychain`, `os_keystore`, `tpm_sealed`, or `ephemeral_test`. |
| platform | text | yes | Operating system platform: `macos`, `windows`, or `linux`. |
| team_id | text | no | Dedicated Apple Developer Team ID (`KEY_HELPER_TEAM_ID`) for macOS Data Protection Keychain isolation; `null` on other platforms. |
| access_group | text | no | macOS Keychain access group (`<KEY_HELPER_TEAM_ID>.ai.promptdriven.key-helper`) unreachable by routine `pdd` CLI updates; `null` on other platforms. |
| data_protection_keychain | bool | yes | `true` only on macOS (`kSecUseDataProtectionKeychain = true`); `false` elsewhere. |
| accessible | text | no | `after_first_unlock_this_device_only` on macOS; `null` elsewhere. |
| tpm_device_path | text | no | `/dev/tpmrm0` (or configured TPM resource manager path) when `backend_kind` is `tpm_sealed`; `null` otherwise. |
| security_warning | text | no | Non-null exact warning on Windows and Linux without `--tpm`: `"Warning: On Windows and Linux, any program running as your OS user can read logins stored in the OS keystore. Use --tpm on a headless machine with TPM 2.0 sealing."`; `null` on macOS or `tpm_sealed`. |
| export_supported | bool | yes | Always `false`. Key Helper never implements any export, dump, print, or raw secret-read operation. |

### LocalSeatQuota

Writer: [key-helper](../prompts/cli/key-helper.prompt.md). Non-secret local metadata for one Path A provider login stored exclusively on the user's machine; raw credentials live only inside [KeyHelperBackend](#keyhelperbackend) and never appear in this record.

| Field | Type | Req | Rules |
|---|---|---|---|
| account_id | text | yes | Stable local seat identifier. |
| provider | text | yes | One of `codex`, `claude`, or `agy`. |
| label | text | yes | Sanitized single-line seat label. |
| payer_kind | text | yes | Billing/payer boundary: `personal_subscription`, `paid_api`, or `org_seat`. Auto-switching never crosses `payer_kind` silently. |
| status | text | yes | One of `ready`, `cooling`, `paused`, or `reauth_required`. |
| five_hour_used_percent | number | yes | Local 5-hour quota utilization from `0` to `100`. |
| weekly_used_percent | number | yes | Local 7-day quota utilization from `0` to `100`. |
| five_hour_reset_at | text | no | RFC 3339 UTC timestamp for next 5-hour window reset, or `null`. |
| weekly_reset_at | text | no | RFC 3339 UTC timestamp for next 7-day window reset, or `null`. |
| awake_reset_pending | bool | yes | `true` when this machine tracks an upcoming awake-machine reset for the seat. |
| pinned | bool | yes | `true` when manually pinned by the user; auto-switching never overrides a pinned seat. |
| auto_switch_enabled | bool | yes | User-controlled flag enabling local auto-switching within the same `payer_kind`. |
| stored_locally_only | bool | yes | Always `true` for Path A seats; PDD servers never receive the underlying credential. |

### BuildPinPolicy

Writer: [build-pinning](../prompts/cli/build-pinning.prompt.md). Local Day-1 personal Build Pinning and optional team reviewer attestation policy persisted atomically with Unix mode `0600`.

| Field | Type | Req | Rules |
|---|---|---|---|
| schema_version | text | yes | Always `pdd.build-pinning.v1`. |
| pinned_builds | object | yes | Map keyed by component (`gateway` or `key_helper`), each holding `{ build_hash, hash_alg, pinned_at, note? }`. Missing entry means no build is approved (silence never approves). |
| required_reviewer_pubkeys | array | yes | Sorted, unique list of 64-char lowercase hex Ed25519 reviewer public keys configured via `require-attestation`. Empty when no team reviewer policy is set. |
| enforce_hold_gate | bool | yes | `true` by default; blocks switching to a new build during an active `+48h HOLD` or when finalized vote/log state is missing. |
| updated_at | text | no | RFC 3339 UTC timestamp of the latest atomic write, or `null` before first write. |

## Messages

### PairingEnvelope

Ciphertext-only device pairing payload transmitted through PDD's `/v1/pairing` relay; neither the relay nor any PDD server can read the encrypted login.

| Field | Type | Req | Rules |
|---|---|---|---|
| session_id | text | yes | Single-use pairing session identifier; replayed IDs are rejected unconditionally. |
| sender_device_id | text | yes | Enrolled sender device identifier. |
| recipient_device_id | text | yes | Enrolled recipient device identifier. |
| ephemeral_pubkey_b64 | text | yes | Base64-encoded 32-byte ephemeral X25519 public key generated fresh per envelope. |
| nonce_b64 | text | yes | Base64-encoded 12-byte AEAD nonce. |
| ciphertext_b64 | text | yes | Base64-encoded AES-256-GCM ciphertext and 16-byte authentication tag. |
| aad_hash_hex | text | yes | 64-char lowercase hex SHA-256 domain-separated transcript hash binding `"pdd-pairing-v1"`, session ID, both device IDs, both signing pubkeys, ephemeral pubkey, recipient X25519 pubkey, and nonce. |
| sender_signature_b64 | text | yes | Base64-encoded 64-byte Ed25519 signature by the sender device over `aad_hash_hex` and the ciphertext authentication tag. |
| ttl_seconds | integer | yes | Positive envelope lifetime in seconds (`1..3600`); expired envelopes are rejected. |

### NitroAttestationCheck

Result of checking a fresh AWS Nitro enclave attestation against [BuildPinPolicy](#buildpinpolicy) before sending any token to a pod node.

| Field | Type | Req | Rules |
|---|---|---|---|
| component | text | yes | Attested component: `gateway` or `key_helper`. |
| pcr0_hash | text | yes | Normalized lowercase hex PCR0 image hash reported by the attestation document. |
| pinned_build_hash | text | no | Locally pinned build hash for `component`, or `null` when unpinned. |
| decision | text | yes | Either `approved` or `refused`. |
| approved | bool | yes | `true` only when `decision` is `approved`. |
| error_code | text | no | `null` when `approved`; otherwise one of `invalid_component`, `attestation_signature_invalid`, `nonce_mismatch`, `attestation_stale`, `node_pubkey_mismatch`, `build_not_pinned`, `build_hash_mismatch`, `reviewer_attestation_missing`, `reviewer_attestation_invalid`, or `active_hold_or_missing_log`. |
| reason | text | yes | Single-line plain-English explanation naming why attestation passed or failed. |
