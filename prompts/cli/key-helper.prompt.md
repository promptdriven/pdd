# key-helper

Runs the Path A local-only Key Helper CLI to keep AI provider logins strictly on the user's machine with zero export surface, operate offline quota display and payer-safe local seat selection with `PDD_TELEMETRY=0`, pair devices over a ciphertext-only relay, and manage personal build pinning.

Uploading refresh tokens to a cloud database, leaking credentials through an export flag, emitting default telemetry when PDD domains are blocked, or accepting a tampered pairing envelope would defeat Path A local custody. Enforcing zero export, offline local execution, authenticated pairing, and personal build pinning protects every local login from Day 1.

**In short**
- Starts when a person or wrapper runs `key-helper` (`status`, `store`, `quota`, `select`, `pair-enroll`, `pair-trust`, `pair-seal`, `pair-open`, `pin-build`, `require-attestation`, or `verify-attestation`).
- Limits: zero export/dump/reveal commands or `--raw`/`--show-secret` flags; zero telemetry HTTP calls when `PDD_TELEMETRY=0` (Path A default); pairing TTL `1..3600` seconds with `6`-digit SAS code and single-use `session_id` replay protection; zero silent payer switches.
- When it says no: any export attempt exits `2` with `export_forbidden: Key Helper has no export command; logins never leave local custody`; missing TPM exits `1` with `tpm_unavailable`; silent payer switch exits `1` with `payer_switch_refused`; tampered or replayed pairing exits `1` with `pairing_mitm_rejected`, `pairing_sas_mismatch`, `pairing_expired`, or `pairing_replay_rejected`.

![Inputs, outputs and dependencies of cli/key-helper](../../.pdd/cards/cli/key-helper.prompt.svg)

<details>
<summary>Inputs, outputs &amp; dependencies</summary>

## Commands

Entry: `main({ argv, stdin? })`

| Command | Takes | Returns | Errors | Calls |
|---|---|---|---|---|
| `main` | `{ argv: text[], stdin?: text, env?: object, platform?: text, tpm_available?: bool }` | `{ exit_code: int, stdout: text, stderr: text }` | — | `keystore.put_secret`, `seat_store.get`, `seat_store.put`, `pairing_store.get`, `pairing_store.put`, `clock.now`, `crypto.seal_pairing`, `crypto.open_pairing`, `relay.send`, `relay.receive`, `telemetry.emit`, `build-pinning.pin_build`, `build-pinning.require_attestation`, `build-pinning.verify_enclave_attestation` |

## Shared state

- `local_seat_pool` — `r/w` — [LocalSeatQuota](../../contracts/key-helper.md#localseatquota)

## External ports

- `keystore.put_secret` stores a credential inside the local OS keystore or TPM container (`{ account_id, provider, backend_kind, secret }`) without returning or echoing the secret.
- `seat_store.get` reads non-secret local seat records (`{ key }`).
- `seat_store.put` saves non-secret local seat records (`{ key, value }`).
- `pairing_store.get` reads consumed pairing session IDs (`{ key }`).
- `pairing_store.put` marks a pairing session ID consumed (`{ key, value }`).
- `clock.now` returns `{ now: text, epoch_s?: int }`.
- `crypto.seal_pairing` seals a local credential into a ciphertext-only [PairingEnvelope](../../contracts/key-helper.md#pairingenvelope) and returns `{ envelope, sas_code }`.
- `crypto.open_pairing` authenticates and decrypts a [PairingEnvelope](../../contracts/key-helper.md#pairingenvelope) against enrolled device keys and returns `{ ok: bool, error_code?: text, sas_code?: text, account_id?: text, provider?: text, label?: text, secret?: text }`.
- `relay.send` transmits a ciphertext-only [PairingEnvelope](../../contracts/key-helper.md#pairingenvelope) to `/v1/pairing`.
- `relay.receive` fetches a ciphertext-only [PairingEnvelope](../../contracts/key-helper.md#pairingenvelope) from `/v1/pairing` by `session_id`.
- `telemetry.emit` emits optional client timing telemetry; MUST receive `0` calls whenever `PDD_TELEMETRY=0` or unset in Path A.

## Dependencies

- [Personal build pinning](build-pinning.prompt.md)
- [KeyHelperBackend](../../contracts/key-helper.md#keyhelperbackend)
- [LocalSeatQuota](../../contracts/key-helper.md#localseatquota)
- [PairingEnvelope](../../contracts/key-helper.md#pairingenvelope)
- [BuildPinPolicy](../../contracts/key-helper.md#buildpinpolicy)
- [NitroAttestationCheck](../../contracts/key-helper.md#nitroattestationcheck)

</details>

## Sam keeps her logins local and pairs a second laptop

Sam runs `key-helper status --json` on her Linux workstation with `PDD_TELEMETRY=0` and all PDD domains blocked. Key Helper reports `backend_kind: "os_keystore"`, `export_supported: false`, and prints the honest Windows/Linux OS keystore warning recommending `--tpm` for headless machines. When she tries `key-helper export`, it refuses immediately with exit `2` and `export_forbidden: Key Helper has no export command; logins never leave local custody`. Next she stores her Codex login from stdin, views her local quota table and awake-machine reset window with `key-helper quota`, and runs `key-helper select --provider codex`: the local optimizer picks her healthiest personal seat without touching any PDD server or silently switching to her paid API key. Later she pairs her second laptop via `pair-seal` and `pair-open`: a tampered relay envelope is rejected with `pairing_mitm_rejected`, while the authentic envelope with matching 6-digit SAS code is stored locally and its session ID is burned against replay.

## Dispatching local Key Helper commands

### `main`

Parses `argv`, enforces the zero-export guardrail first, resolves the platform custody backend, runs the requested local operation, and returns `{ exit_code, stdout, stderr }`.

**Every export or secret-reveal invocation fails closed before touching storage or network, direct local work executes with zero telemetry or PDD network calls when `PDD_TELEMETRY=0`, and pairing rejects every tampered, SAS-mismatched, expired, or replayed envelope.**

```mermaid
flowchart TD
  start["CLI invocation received"] --> exp{"Export or raw secret requested?"}
  exp -- "Yes" --> forbid["Exit usage error and refuse export"]
  exp -- "No" --> route{"Which command?"}
  route -- "Status or store" --> back["Resolve platform or TPM backend"]
  route -- "Quota or select" --> off["Run offline local optimizer"]
  route -- "Pairing" --> pair["Verify transcript, SAS, TTL, replay"]
  route -- "Pinning" --> pin["Delegate to build pinning rules"]
  back --> done["Return sanitized CLI result"]
  off --> done
  pair --> done
  pin --> done
```

#### Zero-export guardrail (highest priority)

Check `argv` before every other rule, storage read, or external port call:

- If the first non-flag token (lowercased) is any of `export`, `dump`, `print`, `show-secret`, `reveal`, `get-secret`, `cat`, or `read-secret`, OR if any token in `argv` (lowercased, before `=`) is `--raw`, `--show-secret`, `--reveal`, `--dump`, `--export`, `--print-secret`, or `--plaintext`:
  - Return `{ exit_code: 2, stdout: "", stderr: "export_forbidden: Key Helper has no export command; logins never leave local custody\n" }`.
  - Make `0` calls to `keystore.put_secret`, `seat_store.get`, `seat_store.put`, `relay.send`, `relay.receive`, and `telemetry.emit`.

#### Platform custody backends and honest warnings

Resolve `effective_platform` from input `platform` (lowercased; default `"linux"`):

- When `--tpm` is present:
  - Require `tpm_available` to be `true`. If not `true`, return `{ exit_code: 1, stdout: "", stderr: "tpm_unavailable: TPM 2.0 device (/dev/tpmrm0) is not available\n" }` with `0` keystore or seat-store writes.
  - Otherwise resolve `backend` as `{ backend_kind: "tpm_sealed", platform: effective_platform, team_id: null, access_group: null, data_protection_keychain: false, accessible: null, tpm_device_path: "/dev/tpmrm0", security_warning: null, export_supported: false }`.
- When `--tpm` is absent and `effective_platform` is `"macos"`:
  - Resolve `backend` as `{ backend_kind: "macos_data_protection_keychain", platform: "macos", team_id: "KEY_HELPER_TEAM_ID", access_group: "KEY_HELPER_TEAM_ID.ai.promptdriven.key-helper", data_protection_keychain: true, accessible: "after_first_unlock_this_device_only", tpm_device_path: null, security_warning: null, export_supported: false }`.
- When `--tpm` is absent and `effective_platform` is `"windows"` or `"linux"`:
  - Resolve `backend` as `{ backend_kind: "os_keystore", platform: effective_platform, team_id: null, access_group: null, data_protection_keychain: false, accessible: null, tpm_device_path: null, security_warning: "Warning: On Windows and Linux, any program running as your OS user can read logins stored in the OS keystore. Use --tpm on a headless machine with TPM 2.0 sealing.", export_supported: false }`.

#### Offline telemetry rule

In Path A, telemetry is disabled whenever `env.PDD_TELEMETRY` is `"0"` or omitted (default offline boundary). Never call `telemetry.emit` when `env.PDD_TELEMETRY` is `"0"` or omitted, and never call `relay.send` or `relay.receive` during `status`, `store`, `quota`, or `select`.

#### Subcommands

- **`status [--tpm] [--json]`**:
  - Resolve `backend` (failing closed with `tpm_unavailable` if `--tpm` is set and unavailable).
  - Read current seats from `seat_store.get` (`{ key: "seats" }`, treating missing/null as `[]`).
  - Determine `telemetry_disabled`: `true` when `env.PDD_TELEMETRY` is `"0"` or omitted.
  - With `--json`, write one JSON object to `stdout` ending with `\n`: `{ backend, seat_count, export_supported: false, telemetry_disabled, security_warning: backend.security_warning }`. Without `--json`, print a human summary containing `backend_kind`, `export_supported: false`, and `backend.security_warning` when non-null. Exit `0`.

- **`store --provider <codex|claude|agy> --label <LABEL> --payer <personal_subscription|paid_api|org_seat> [--account-id <ID>] [--tpm] [--json]`**:
  - Validate `--provider` in `codex`, `claude`, `agy`; non-blank `--label`; `--payer` in `personal_subscription`, `paid_api`, `org_seat`; and non-blank `stdin` secret payload. Reject invalid flags or empty `stdin` with `exit_code: 2` and zero writes.
  - Resolve `backend` (failing closed with `tpm_unavailable` if `--tpm` is set and unavailable).
  - Call `keystore.put_secret` with `{ account_id, provider, backend_kind: backend.backend_kind, secret: trimmed_stdin }` (defaulting `account_id` to `"local-" + provider + "-" + label` when `--account-id` is omitted).
  - Save non-secret [LocalSeatQuota](../../contracts/key-helper.md#localseatquota) metadata (never containing `stdin`!) into `seat_store.put` (`{ key: "seats", value: updated_seats }`) with `stored_locally_only: true`, `status: "ready"`, `five_hour_used_percent: 0`, `weekly_used_percent: 0`, `awake_reset_pending: false`, `pinned: false`, `auto_switch_enabled: true`.
  - Never include raw `stdin` bytes anywhere in `stdout`, `stderr`, or `seat_store`.
  - With `--json`, emit `{ stored: true, account_id, provider, label, payer_kind, backend_kind: backend.backend_kind, stored_locally_only: true, export_supported: false, security_warning: backend.security_warning }` + `\n` and exit `0`.

- **`quota [--provider <codex|claude|agy>] [--json]`**:
  - Run 100% offline (`0` calls to `telemetry.emit`, `relay.send`, `relay.receive`).
  - Read `seats` from `seat_store.get` (`{ key: "seats" }`) and `now` from `clock.now`.
  - Filter by `--provider` when supplied (rejecting unknown providers with `exit_code: 2`).
  - For each seat, compute `awake_reset_visible`: `true` when `awake_reset_pending` is `true` or `five_hour_reset_at` / `weekly_reset_at` is non-null, with `next_reset_at` set to the earlier non-null of `five_hour_reset_at` and `weekly_reset_at`.
  - With `--json`, emit `{ offline_only: true, telemetry_disabled: true, as_of: now, seats: [...] }` + `\n` and exit `0`.

- **`select --provider <codex|claude|agy> [--current <ACCOUNT_ID>] [--pin <LABEL>] [--override <LABEL>] [--allow-payer-switch] [--json]`**:
  - Run 100% offline (`0` calls to `telemetry.emit`, `relay.send`, `relay.receive`).
  - Validate `--provider` in `codex`, `claude`, `agy` (else `exit_code: 2`).
  - Read `seats` from `seat_store.get` (`{ key: "seats" }`). Filter to seats for `--provider`.
  - Apply selection rules in exact top-to-bottom order:
    1. **Explicit `--pin <LABEL>` or `--override <LABEL>`**: find exact label match for `--provider`. If missing, exit `1` with `stderr: "seat_not_found: no local seat matching label\n"`. If status is `reauth_required` or `paused`, exit `1` with `stderr: "seat_unavailable: seat requires reauth or is paused\n"`. When `--pin` is passed, mark that seat `pinned: true` (clearing `pinned` on sibling seats for that provider) and save via `seat_store.put`. Return `{ selected_account_id, label, provider, payer_kind, mode: "pinned" | "override", pinned: bool, awake_reset_at, offline_only: true }`, exit `0`.
    2. **Existing pinned seat**: if any seat for `--provider` has `pinned: true` and status is `ready` or `cooling`, retain it without auto-switching (`mode: "pinned"`, `pinned: true`), exit `0`.
    3. **Current seat healthy**: if `--current <ACCOUNT_ID>` names a `ready` seat for `--provider`, retain it (`mode: "retained"`), exit `0`.
    4. **User-controlled auto-switch with payer boundary**: let `origin_payer` be the `payer_kind` of the `--current` seat (or the sole cooling seat if `--current` is omitted). Find all `ready` seats for `--provider` with `auto_switch_enabled: true`.
       - Keep candidates matching `origin_payer` (or all ready candidates when `origin_payer` is absent or `--allow-payer-switch` is passed).
       - If no same-payer candidate is ready, check whether another `ready` seat exists with a different `payer_kind`: if so, refuse silent payer switching with `exit_code: 1`, `stdout: ""`, and `stderr: "payer_switch_refused: Refused silent payer switch from <origin_payer> to <other_payer>; pass --override <LABEL> or --allow-payer-switch.\n"`.
       - If no ready candidate exists at all, exit `1` with `stderr: "all_cooling: no ready local seat available\n"`.
       - Rank eligible candidates by lowest `weekly_used_percent`, then lowest `five_hour_used_percent`, then earliest `weekly_reset_at` (nulls last), then lexical `label`. Return `{ selected_account_id, label, provider, payer_kind, mode: "auto_switched", pinned: false, awake_reset_at, offline_only: true }`, exit `0`.

- **`pair-enroll --device-id <ID> --label <LABEL> [--json]`** and **`pair-trust [--json]`**:
  - `pair-enroll` validates `device_id` (`1..=128` ASCII letters, digits, `-`, or `_`, rejecting `/`, `\`, or `..` with exit `2` `invalid_device_id`), generates local Ed25519 + X25519 keypairs encrypted at rest inside the local keystore (`0600`), and outputs only the public enrollment bundle.
  - `pair-trust` reads a peer's enrolled public key JSON from `stdin`, validates its `device_id` and key lengths, and records it atomically (`0600`) in `pairing_store.put` under key `"trusted_peers"`.

- **`pair-seal --session <ID> --sender <DEV_A> --recipient <DEV_B> --account <ACCOUNT_ID> --ttl <SEC> [--json]`**:
  - Validate non-blank `session`, valid `sender` and `recipient` device IDs, non-blank `account`, and integer `ttl` in `1..3600` (else `exit_code: 2`).
  - Read `trusted_peers` via `pairing_store.get({ key: "trusted_peers" })` and resolve `--recipient <DEV_B>` strictly from that local trusted peer registry (never accepting ad-hoc unverified recipient keys on CLI or stdin; unknown peer fails closed with `exit_code: 1`, `stderr: "recipient_not_trusted: recipient device is not in local trusted peer registry\n"` and `0` relay calls).
  - Call `crypto.seal_pairing` with `{ session_id, sender_device_id, recipient_device_id, account_id, ttl_seconds }` (binding authenticated `payer_kind`, `issued_at_s`, and `ttl_seconds` inside the encrypted payload), receiving `{ envelope, sas_code }`.
  - Send ONLY `envelope` (ciphertext-only, never raw secret!) via `relay.send`.
  - Emit `{ ok: true, session_id, sas_code, ciphertext_only: true, envelope }` (with `--json`) and exit `0`.

- **`pair-open --session <ID> --recipient <DEV_B> [--sas <6DIGITS>] [--json]`**:
  - Validate non-blank `session` and valid `recipient` device ID (else `exit_code: 2`).
  - Acquire the local replay-guard file lock before checking consumed sessions. Read consumed session set from `pairing_store.get` (`{ key: "consumed_sessions" }`, default `{}`). If `consumed_sessions[session_id]` is truthy, refuse immediately with `exit_code: 1`, `stderr: "pairing_replay_rejected: pairing session already consumed\n"` and `0` writes to `keystore.put_secret`.
  - Fetch ciphertext envelope via `relay.receive` (`{ session_id, recipient_device_id }`), confirm `envelope.session_id == session_id`, and confirm `envelope.sender_device_id` is present in `pairing_store.get({ key: "trusted_peers" })` (else fail closed with `exit_code: 1`, `sender_not_trusted`).
  - Check outer expiry using `clock.now`: if `envelope.created_at_s + envelope.ttl_seconds < now_epoch_s` (when `created_at_s` and `now_epoch_s` are available), refuse with `exit_code: 1`, `stderr: "pairing_expired: pairing envelope expired\n"` and `0` writes.
  - Call `crypto.open_pairing` with `{ envelope, recipient_device_id }` (which verifies Ed25519 signature, X25519 ECDH, AES-256-GCM authentication, and the authenticated inner `issued_at_s` and `ttl_seconds == envelope.ttl_seconds`). If `ok` is not `true`, refuse with `exit_code: 1`, `stderr: "<error_code_or_pairing_mitm_rejected>: pairing authentication failed\n"` (using `pairing_mitm_rejected` when `error_code` is omitted), and `0` writes to `keystore.put_secret` or `pairing_store.put`.
  - If `--sas <6DIGITS>` is supplied and does not equal the returned `sas_code`, refuse with `exit_code: 1`, `stderr: "pairing_sas_mismatch: verification code did not match sender\n"` and `0` writes to `keystore.put_secret` or `pairing_store.put`.
  - Otherwise mark `consumed_sessions[session_id] = true` via `pairing_store.put`, store the decrypted credential locally via `keystore.put_secret` (preserving the authenticated `payer_kind` in local seat metadata and NEVER echoing the credential in `stdout` or `stderr`!), and emit `{ ok: true, session_id, sas_code, stored_locally: true }` + `\n` with `exit_code: 0`.

- **`pin-build`, `require-attestation`, and `verify-attestation`**:
  - `pin-build` and `require-attestation` delegate directly to [Personal build pinning](build-pinning.prompt.md) (`pin_build`, `require_attestation`).
  - `verify-attestation --root-pubkey-hex <HEX> --challenge-nonce <NONCE> --target-node-pubkey-hex <HEX> [--component gateway|key_helper] [--reviewer-key <HEX>] [--reviewer-sig <HEX>] [--hold-state clear|active_hold|missing_log] [--switching-to-new-build] [--json]` reads a signed Nitro attestation document (`COSE_Sign1`) from `stdin`, cryptographically verifies its signature against `--root-pubkey-hex` using the local system clock (never trusting a caller-supplied signature boolean or timestamp), and delegates policy evaluation to `build-pinning.verify_enclave_attestation`. Exit `0` when saved/approved, `1` when refused or reviewer verification fails, and `2` on invalid arguments.

- **Unknown command**: exit `2` with `stderr: "unknown_command: unsupported key-helper subcommand\n"` and zero writes.
