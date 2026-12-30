// Prompt: prompts/cli/key-helper.prompt.md

//! Path A Local-Only Key Helper CLI command dispatcher.
//!
//! NON-NEGOTIABLE GUARDRAILS:
//! - No `export`, `dump`, `print`, `show-secret`, `reveal`, `--raw`, or raw secret-read
//!   command or flag exists anywhere. Every such attempt is rejected first with exit code `2`
//!   and `"export_forbidden: Key Helper has no export command; logins never leave local custody"`.
//! - `pair-seal` and `pair-open` resolve peer public keys strictly from the local `0600`
//!   `TrustedPeerRegistry` (never accepting ad-hoc peer keys on CLI or stdin).
//! - `verify-attestation` performs real cryptographic Ed25519 COSE_Sign1 verification against
//!   an explicit `--root-pubkey-hex`, `--challenge-nonce`, `--target-node-pubkey-hex`, and the
//!   real local system clock (`Utc::now().timestamp()`), never trusting caller-supplied booleans.
//! - Compile-time `option_env!("KEY_HELPER_TEAM_ID")` governs macOS Team ID isolation; no runtime
//!   env override exists for Team ID or TPM device paths.

use crate::offline::{
    build_quota_table, is_telemetry_disabled, select_local_seat, LocalSeatQuota, LocalSeatStore,
    OfflineTelemetryGuard, PayerKind, Provider, SeatStatus, SelectSeatRequest,
};
use crate::pairing::{
    lock_pairing_replay_guard, open_and_store_pairing_envelope, seal_account_for_pairing,
    validate_device_id, DeviceIdentity, EnrolledDevicePublic, PairingEnvelope, PairingReplayGuard,
    SealAccountRequest, TrustedPeerRegistry,
};
use crate::pinning::{
    pin_build, require_attestation, verify_signed_nitro_document, BuildPinStore, Component,
    HoldState, SignedNitroAttestationDocument,
};
use crate::store::{
    resolve_backend, resolve_key_helper_home, KeyStoreBackend, LocalKeyStore, Platform,
};
use chrono::Utc;
use serde_json::json;
use std::collections::BTreeMap;
use zeroize::Zeroizing;

pub const EXPORT_FORBIDDEN_MESSAGE: &str =
    "export_forbidden: Key Helper has no export command; logins never leave local custody";

const FORBIDDEN_SUBCOMMANDS: &[&str] = &[
    "export",
    "dump",
    "print",
    "show-secret",
    "reveal",
    "get-secret",
    "cat",
    "read-secret",
];

const FORBIDDEN_FLAGS: &[&str] = &[
    "--raw",
    "--show-secret",
    "--reveal",
    "--dump",
    "--export",
    "--print-secret",
    "--plaintext",
];

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CliOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

impl CliOutput {
    fn ok(stdout: String) -> Self {
        Self {
            exit_code: 0,
            stdout,
            stderr: String::new(),
        }
    }

    fn err(exit_code: i32, msg: impl Into<String>) -> Self {
        let mut s = msg.into();
        if !s.ends_with('\n') {
            s.push('\n');
        }
        Self {
            exit_code,
            stdout: String::new(),
            stderr: s,
        }
    }
}

/// Checks whether ANY subcommand or flag attempts to export, dump, reveal, or print raw secrets.
pub fn is_forbidden_export_invocation(argv: &[String]) -> bool {
    let mut seen_subcommand = false;
    for raw in argv {
        let lower = raw.trim().to_ascii_lowercase();
        let flag_name = lower.split('=').next().unwrap_or(lower.as_str());
        if FORBIDDEN_FLAGS.contains(&flag_name) {
            return true;
        }
        if !seen_subcommand && !lower.starts_with('-') && !lower.is_empty() {
            seen_subcommand = true;
            if FORBIDDEN_SUBCOMMANDS.contains(&lower.as_str()) {
                return true;
            }
        }
    }
    false
}

fn flag_present(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn flag_value<'a>(args: &'a [String], flag: &str) -> Option<&'a str> {
    let prefix = format!("{flag}=");
    let mut i = 0;
    while i < args.len() {
        if args[i] == flag {
            return args.get(i + 1).map(String::as_str);
        }
        if let Some(val) = args[i].strip_prefix(&prefix) {
            return Some(val);
        }
        i += 1;
    }
    None
}

fn first_positional(args: &[String]) -> Option<&str> {
    let mut i = 0;
    while i < args.len() {
        let tok = args[i].as_str();
        if tok.starts_with("--") {
            if !tok.contains('=')
                && matches!(
                    tok,
                    "--provider"
                        | "--label"
                        | "--payer"
                        | "--account-id"
                        | "--account"
                        | "--current"
                        | "--pin"
                        | "--override"
                        | "--session"
                        | "--sender"
                        | "--recipient"
                        | "--ttl"
                        | "--sas"
                        | "--component"
                        | "--note"
                        | "--reviewer-key"
                        | "--reviewer-sig"
                        | "--device-id"
                        | "--root-pubkey-hex"
                        | "--challenge-nonce"
                        | "--target-node-pubkey-hex"
                        | "--hold-state"
                )
            {
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        return Some(tok);
    }
    None
}

fn help_text() -> String {
    [
        "pdd-key-helper — Path A local-only credential helper (zero export surface)",
        "",
        "Usage: pdd-key-helper <command> [options]",
        "",
        "Commands:",
        "  status [--tpm] [--json]                     Show local custody backend and security posture",
        "  store --provider P --label L --payer K      Store provider login from stdin locally only",
        "  quota [--provider P] [--json]               Display offline local quota and reset visibility",
        "  select --provider P [options]               Run offline local optimizer and payer-safe switch",
        "  pair-enroll --device-id ID --label L        Generate encrypted local Ed25519 + X25519 identity",
        "  pair-trust [--json]                         Register enrolled peer public JSON from stdin",
        "  pair-seal --session S --sender A --recipient B --account ID [--ttl SEC] [--json]",
        "  pair-open --session S --recipient B [--sas 6DIGITS] [--json]",
        "  pin-build <HASH> [--component C]            Pin approved gateway or key_helper build hash",
        "  require-attestation <REVIEWER_PUBKEY_HEX>   Require team Ed25519 reviewer signature",
        "  verify-attestation --root-pubkey-hex H --challenge-nonce N --target-node-pubkey-hex K [--json]",
        "",
        "Note: Key Helper has NO export command; logins never leave local custody.",
        "",
    ]
    .join("\n")
}

/// Main checkable CLI entry point.
pub fn run_cli(
    argv: &[String],
    stdin: Option<&str>,
    env: &BTreeMap<String, String>,
    platform_override: Option<Platform>,
    tpm_available_override: Option<bool>,
) -> CliOutput {
    // 1. ZERO EXPORT GUARDRAIL — always runs before touching disk, keystore, or network.
    if is_forbidden_export_invocation(argv) {
        return CliOutput::err(2, EXPORT_FORBIDDEN_MESSAGE);
    }

    if argv.is_empty() || argv[0] == "--help" || argv[0] == "-h" || argv[0] == "help" {
        return CliOutput::ok(help_text());
    }
    if argv[0] == "--version" || argv[0] == "-V" {
        return CliOutput::ok(format!("pdd-key-helper {}\n", env!("CARGO_PKG_VERSION")));
    }

    let subcommand = argv[0].trim().to_ascii_lowercase();
    let rest = &argv[1..];
    let want_json = flag_present(rest, "--json");
    let require_tpm = flag_present(rest, "--tpm");
    let platform = platform_override
        .or_else(|| {
            env.get("PDD_KEY_HELPER_PLATFORM")
                .and_then(|s| Platform::parse(s))
        })
        .unwrap_or_else(Platform::current);
    let home = resolve_key_helper_home(env);
    let telemetry_guard = OfflineTelemetryGuard::new();
    let now = Utc::now();
    let now_iso = now.to_rfc3339_opts(chrono::SecondsFormat::Secs, true);
    let now_s = now.timestamp();

    match subcommand.as_str() {
        "status" => {
            let backend = match resolve_backend(platform, require_tpm, None, tpm_available_override)
            {
                Ok(b) => b,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let seat_store = LocalSeatStore::in_home(&home);
            let seat_count = seat_store.load().map(|s| s.len()).unwrap_or(0);
            let telemetry_disabled = is_telemetry_disabled(env);
            if want_json {
                let body = json!({
                    "backend": backend,
                    "seat_count": seat_count,
                    "export_supported": false,
                    "telemetry_disabled": telemetry_disabled,
                    "telemetry_calls": telemetry_guard.calls(),
                    "security_warning": backend.security_warning,
                });
                CliOutput::ok(format!(
                    "{}\n",
                    serde_json::to_string_pretty(&body).unwrap()
                ))
            } else {
                let mut lines = vec![
                    format!("backend_kind: {}", backend.backend_kind.as_str()),
                    format!("platform: {}", backend.platform.as_str()),
                    format!("seat_count: {seat_count}"),
                    "export_supported: false".to_string(),
                    format!("telemetry_disabled: {telemetry_disabled}"),
                ];
                if let Some(ref ag) = backend.access_group {
                    lines.push(format!("access_group: {ag}"));
                }
                if let Some(ref w) = backend.security_warning {
                    lines.push(w.clone());
                }
                CliOutput::ok(format!("{}\n", lines.join("\n")))
            }
        }
        "store" => {
            let provider = match flag_value(rest, "--provider").and_then(Provider::parse) {
                Some(p) => p,
                None => {
                    return CliOutput::err(
                        2,
                        "invalid_args: --provider must be codex, claude, or agy",
                    )
                }
            };
            let label = match flag_value(rest, "--label")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(l) => l.to_string(),
                None => return CliOutput::err(2, "invalid_args: --label is required"),
            };
            let payer = match flag_value(rest, "--payer").and_then(PayerKind::parse) {
                Some(k) => k,
                None => return CliOutput::err(
                    2,
                    "invalid_args: --payer must be personal_subscription, paid_api, or org_seat",
                ),
            };
            let secret_raw = match stdin.map(str::trim).filter(|s| !s.is_empty()) {
                Some(s) => Zeroizing::new(s.to_string()),
                None => {
                    return CliOutput::err(
                        2,
                        "invalid_args: credential payload must be supplied on stdin",
                    )
                }
            };
            let account_id = flag_value(rest, "--account-id")
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .map(str::to_string)
                .unwrap_or_else(|| format!("local-{}-{label}", provider.as_str()));

            let store = match LocalKeyStore::open(
                home.clone(),
                platform,
                require_tpm,
                None,
                tpm_available_override,
            ) {
                Ok(s) => s,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let receipt = match store.store_secret(&account_id, provider.as_str(), secret_raw) {
                Ok(r) => r,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };

            let seat_store = LocalSeatStore::in_home(&home);
            let mut seats = match seat_store.load() {
                Ok(s) => s,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            seats.retain(|s| s.account_id != account_id);
            seats.push(LocalSeatQuota {
                account_id: account_id.clone(),
                provider,
                label: label.clone(),
                payer_kind: payer,
                status: SeatStatus::Ready,
                five_hour_used_percent: 0.0,
                weekly_used_percent: 0.0,
                five_hour_reset_at: None,
                weekly_reset_at: None,
                awake_reset_pending: false,
                pinned: false,
                auto_switch_enabled: true,
                stored_locally_only: true,
            });
            if let Err(e) = seat_store.save(&seats) {
                return CliOutput::err(1, e.to_string());
            }

            if want_json {
                let body = json!({
                    "stored": true,
                    "account_id": account_id,
                    "provider": provider.as_str(),
                    "label": label,
                    "payer_kind": payer.as_str(),
                    "backend_kind": receipt.backend_kind.as_str(),
                    "stored_locally_only": true,
                    "export_supported": false,
                    "security_warning": receipt.security_warning,
                });
                CliOutput::ok(format!(
                    "{}\n",
                    serde_json::to_string_pretty(&body).unwrap()
                ))
            } else {
                let mut out = format!(
                    "Stored local {} login '{}' ({}) in {}.\n",
                    provider.as_str(),
                    label,
                    account_id,
                    receipt.backend_kind.as_str()
                );
                if let Some(ref warn) = receipt.security_warning {
                    out.push_str(warn);
                    out.push('\n');
                }
                CliOutput::ok(out)
            }
        }
        "quota" => {
            let provider_filter = match flag_value(rest, "--provider") {
                Some(raw) => match Provider::parse(raw) {
                    Some(p) => Some(p),
                    None => {
                        return CliOutput::err(
                            2,
                            "invalid_args: --provider must be codex, claude, or agy",
                        )
                    }
                },
                None => None,
            };
            let seat_store = LocalSeatStore::in_home(&home);
            let seats = match seat_store.load() {
                Ok(s) => s,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let report = build_quota_table(&seats, provider_filter, now_iso, env, &telemetry_guard);
            if want_json {
                CliOutput::ok(format!(
                    "{}\n",
                    serde_json::to_string_pretty(&report).unwrap()
                ))
            } else {
                let mut lines = vec![format!(
                    "Path A Local Quota (offline_only=true, telemetry_disabled={})",
                    report.telemetry_disabled
                )];
                for row in &report.seats {
                    lines.push(format!(
                        "{} | {} | {} | {:?} | 5h={:.0}% | 7d={:.0}% | next_reset={}",
                        row.provider.as_str(),
                        row.label,
                        row.payer_kind.as_str(),
                        row.status,
                        row.five_hour_used_percent,
                        row.weekly_used_percent,
                        row.next_reset_at.as_deref().unwrap_or("none")
                    ));
                }
                CliOutput::ok(format!("{}\n", lines.join("\n")))
            }
        }
        "select" => {
            let provider = match flag_value(rest, "--provider").and_then(Provider::parse) {
                Some(p) => p,
                None => {
                    return CliOutput::err(
                        2,
                        "invalid_args: --provider must be codex, claude, or agy",
                    )
                }
            };
            let seat_store = LocalSeatStore::in_home(&home);
            let mut seats = match seat_store.load() {
                Ok(s) => s,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let req = SelectSeatRequest {
                provider,
                current_account_id: flag_value(rest, "--current").map(str::to_string),
                pin_label: flag_value(rest, "--pin").map(str::to_string),
                override_label: flag_value(rest, "--override").map(str::to_string),
                allow_payer_switch: flag_present(rest, "--allow-payer-switch"),
            };
            let changed_pin = req.pin_label.is_some();
            let result = match select_local_seat(&mut seats, &req, env, &telemetry_guard) {
                Ok(r) => r,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            if changed_pin {
                if let Err(e) = seat_store.save(&seats) {
                    return CliOutput::err(1, e.to_string());
                }
            }
            if want_json {
                CliOutput::ok(format!(
                    "{}\n",
                    serde_json::to_string_pretty(&result).unwrap()
                ))
            } else {
                CliOutput::ok(format!(
                    "Selected {} seat '{}' ({}) [mode={:?}, payer={}, offline_only=true]\n",
                    result.provider.as_str(),
                    result.label,
                    result.selected_account_id,
                    result.mode,
                    result.payer_kind.as_str()
                ))
            }
        }
        "pair-enroll" => {
            let device_id = match flag_value(rest, "--device-id") {
                Some(raw) => {
                    let trimmed = raw.trim();
                    if let Err(e) = validate_device_id(trimmed) {
                        return CliOutput::err(2, e.to_string());
                    }
                    trimmed.to_string()
                }
                None => format!("dev-{}", uuid::Uuid::new_v4()),
            };
            let label = flag_value(rest, "--label")
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .unwrap_or("local-device")
                .to_string();
            let identity = match DeviceIdentity::generate(device_id, label, platform) {
                Ok(id) => id,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            if let Err(e) = identity.save_local(&home) {
                return CliOutput::err(1, e.to_string());
            }
            let enrolled = identity.public_enrollment();
            CliOutput::ok(format!(
                "{}\n",
                serde_json::to_string_pretty(&enrolled).unwrap()
            ))
        }
        "pair-trust" => {
            let raw = match stdin.map(str::trim).filter(|s| !s.is_empty()) {
                Some(s) => s,
                None => {
                    return CliOutput::err(
                        2,
                        "invalid_args: EnrolledDevicePublic JSON must be supplied on stdin",
                    )
                }
            };
            let peer: EnrolledDevicePublic = match serde_json::from_str(raw) {
                Ok(p) => p,
                Err(e) => {
                    return CliOutput::err(2, format!("invalid_args: malformed peer JSON ({e})"))
                }
            };
            if let Err(e) = peer.validate() {
                return CliOutput::err(2, e.to_string());
            }
            let mut registry = match TrustedPeerRegistry::load(&home) {
                Ok(r) => r,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let device_id = peer.device_id.clone();
            if let Err(e) = registry.trust(peer) {
                return CliOutput::err(2, e.to_string());
            }
            if let Err(e) = registry.save(&home) {
                return CliOutput::err(1, e.to_string());
            }
            let body = json!({
                "trusted": true,
                "device_id": device_id,
            });
            CliOutput::ok(format!(
                "{}\n",
                serde_json::to_string_pretty(&body).unwrap()
            ))
        }
        "pair-seal" => {
            let session_id = match flag_value(rest, "--session")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(s) => s,
                None => return CliOutput::err(2, "invalid_args: --session is required"),
            };
            let sender_id = match flag_value(rest, "--sender")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(s) => {
                    if let Err(e) = validate_device_id(s) {
                        return CliOutput::err(2, e.to_string());
                    }
                    s
                }
                None => return CliOutput::err(2, "invalid_args: --sender is required"),
            };
            let recipient_id = match flag_value(rest, "--recipient")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(s) => {
                    if let Err(e) = validate_device_id(s) {
                        return CliOutput::err(2, e.to_string());
                    }
                    s
                }
                None => return CliOutput::err(2, "invalid_args: --recipient is required"),
            };
            let account_id = match flag_value(rest, "--account")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(s) => s,
                None => return CliOutput::err(2, "invalid_args: --account is required"),
            };
            let ttl_seconds: u64 = match flag_value(rest, "--ttl").unwrap_or("300").parse::<u64>() {
                Ok(v) if (1..=3600).contains(&v) => v,
                _ => return CliOutput::err(2, "invalid_args: --ttl must be 1..=3600"),
            };

            let registry = match TrustedPeerRegistry::load(&home) {
                Ok(r) => r,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let recipient_pub = match registry.get_trusted_recipient(recipient_id) {
                Ok(p) => p,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let sender_identity = match DeviceIdentity::load_local(&home, sender_id) {
                Ok(id) => id,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let seat_store = LocalSeatStore::in_home(&home);
            let seats = match seat_store.load() {
                Ok(s) => s,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let seat = match seats.iter().find(|s| s.account_id == account_id) {
                Some(s) => s,
                None => {
                    return CliOutput::err(
                        1,
                        format!("seat_not_found: no local seat '{account_id}'"),
                    )
                }
            };
            let store = match LocalKeyStore::open(
                home.clone(),
                platform,
                require_tpm,
                None,
                tpm_available_override,
            ) {
                Ok(s) => s,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let sealed = match seal_account_for_pairing(
                &store,
                &SealAccountRequest {
                    sender: &sender_identity,
                    recipient_public: recipient_pub,
                    session_id,
                    account_id: &seat.account_id,
                    provider: seat.provider.as_str(),
                    label: &seat.label,
                    payer_kind: seat.payer_kind,
                    ttl_seconds,
                    now_s,
                },
            ) {
                Ok(s) => s,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let body = json!({
                "ok": true,
                "session_id": session_id,
                "sas_code": sealed.sas_code,
                "ciphertext_only": true,
                "envelope": sealed.envelope,
            });
            CliOutput::ok(format!(
                "{}\n",
                serde_json::to_string_pretty(&body).unwrap()
            ))
        }
        "pair-open" => {
            let session_id = match flag_value(rest, "--session")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(s) => s,
                None => return CliOutput::err(2, "invalid_args: --session is required"),
            };
            let recipient_id = match flag_value(rest, "--recipient")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(s) => {
                    if let Err(e) = validate_device_id(s) {
                        return CliOutput::err(2, e.to_string());
                    }
                    s
                }
                None => return CliOutput::err(2, "invalid_args: --recipient is required"),
            };
            let envelope_json = match stdin.map(str::trim).filter(|s| !s.is_empty()) {
                Some(s) => s,
                None => {
                    return CliOutput::err(
                        2,
                        "invalid_args: PairingEnvelope JSON must be supplied on stdin",
                    )
                }
            };
            let envelope: PairingEnvelope = match serde_json::from_str(envelope_json) {
                Ok(e) => e,
                Err(e) => {
                    return CliOutput::err(2, format!("invalid_envelope: malformed JSON ({e})"))
                }
            };
            if envelope.session_id != session_id {
                return CliOutput::err(
                    1,
                    "pairing_mitm_rejected: envelope session_id does not match --session",
                );
            }

            let registry = match TrustedPeerRegistry::load(&home) {
                Ok(r) => r,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let sender_pub = match registry.get_trusted_sender(&envelope.sender_device_id) {
                Ok(p) => p,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let recipient_identity = match DeviceIdentity::load_local(&home, recipient_id) {
                Ok(id) => id,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let store = match LocalKeyStore::open(
                home.clone(),
                platform,
                require_tpm,
                None,
                tpm_available_override,
            ) {
                Ok(s) => s,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };

            // Serialize replay-guard load -> decrypt & store -> atomic replay-guard persist.
            let _lock = match lock_pairing_replay_guard(&home) {
                Ok(l) => l,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let replay_path = home.join("pairing-consumed.json");
            let mut replay_guard = match PairingReplayGuard::load(&replay_path) {
                Ok(g) => g,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let expected_sas = flag_value(rest, "--sas");
            let receipt = match open_and_store_pairing_envelope(
                &store,
                &recipient_identity,
                sender_pub,
                &envelope,
                expected_sas,
                now_s,
                &mut replay_guard,
            ) {
                Ok(r) => r,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            if let Err(e) = replay_guard.save(&replay_path) {
                return CliOutput::err(1, e.to_string());
            }
            if let Some(prov) = Provider::parse(&receipt.provider) {
                let seat_store = LocalSeatStore::in_home(&home);
                if let Ok(mut seats) = seat_store.load() {
                    seats.retain(|s| s.account_id != receipt.account_id);
                    seats.push(LocalSeatQuota {
                        account_id: receipt.account_id.clone(),
                        provider: prov,
                        label: receipt.label.clone(),
                        payer_kind: receipt.payer_kind,
                        status: SeatStatus::Ready,
                        five_hour_used_percent: 0.0,
                        weekly_used_percent: 0.0,
                        five_hour_reset_at: None,
                        weekly_reset_at: None,
                        awake_reset_pending: false,
                        pinned: false,
                        auto_switch_enabled: true,
                        stored_locally_only: true,
                    });
                    let _ = seat_store.save(&seats);
                }
            }
            CliOutput::ok(format!(
                "{}\n",
                serde_json::to_string_pretty(&receipt).unwrap()
            ))
        }
        "pin-build" => {
            let build_hash = match first_positional(rest) {
                Some(h) => h,
                None => return CliOutput::err(2, "invalid_args: pin-build <BUILD_HASH> required"),
            };
            let pin_store = BuildPinStore::from_env(env);
            match pin_build(
                &pin_store,
                flag_value(rest, "--component"),
                build_hash,
                flag_value(rest, "--note"),
                flag_value(rest, "--reviewer-key"),
                flag_value(rest, "--reviewer-sig"),
                &now_iso,
            ) {
                Ok(receipt) => {
                    if want_json {
                        CliOutput::ok(format!(
                            "{}\n",
                            serde_json::to_string_pretty(&receipt).unwrap()
                        ))
                    } else {
                        CliOutput::ok(format!(
                            "Pinned {} build {} ({})\n",
                            receipt.component,
                            receipt.pinned_build.build_hash,
                            receipt.pinned_build.hash_alg
                        ))
                    }
                }
                Err(e) => {
                    let code = match e.code() {
                        "invalid_component" | "invalid_build_hash" => 2,
                        _ => 1,
                    };
                    CliOutput::err(code, e.to_string())
                }
            }
        }
        "require-attestation" => {
            let key = match first_positional(rest) {
                Some(k) => k,
                None => {
                    return CliOutput::err(
                        2,
                        "invalid_args: require-attestation <REVIEWER_PUBKEY_HEX> required",
                    )
                }
            };
            let pin_store = BuildPinStore::from_env(env);
            match require_attestation(&pin_store, key, &now_iso) {
                Ok(receipt) => {
                    if want_json {
                        CliOutput::ok(format!(
                            "{}\n",
                            serde_json::to_string_pretty(&receipt).unwrap()
                        ))
                    } else {
                        CliOutput::ok(format!(
                            "Required team attestation reviewer key {} (total: {})\n",
                            receipt.reviewer_pubkey_hex,
                            receipt.required_reviewer_pubkeys.len()
                        ))
                    }
                }
                Err(e) => CliOutput::err(2, e.to_string()),
            }
        }
        "verify-attestation" => {
            let root_pubkey_hex = match flag_value(rest, "--root-pubkey-hex")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(k) => k,
                None => return CliOutput::err(2, "invalid_args: --root-pubkey-hex is required"),
            };
            let challenge_nonce = match flag_value(rest, "--challenge-nonce")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(n) => n,
                None => return CliOutput::err(2, "invalid_args: --challenge-nonce is required"),
            };
            let target_node_pubkey_hex = match flag_value(rest, "--target-node-pubkey-hex")
                .map(str::trim)
                .filter(|s| !s.is_empty())
            {
                Some(k) => k,
                None => {
                    return CliOutput::err(2, "invalid_args: --target-node-pubkey-hex is required")
                }
            };
            let component = match flag_value(rest, "--component") {
                Some(raw) => match Component::parse(raw) {
                    Some(c) => c,
                    None => {
                        return CliOutput::err(
                            2,
                            "invalid_component: --component must be gateway or key_helper",
                        )
                    }
                },
                None => Component::Gateway,
            };
            let hold_state =
                match flag_value(rest, "--hold-state") {
                    Some(raw) => match HoldState::parse(raw) {
                        Some(h) => Some(h),
                        None => return CliOutput::err(
                            2,
                            "invalid_args: --hold-state must be clear, active_hold, or missing_log",
                        ),
                    },
                    None => Some(HoldState::Clear),
                };
            let switching_to_new_build = flag_present(rest, "--switching-to-new-build");
            let raw = match stdin.map(str::trim).filter(|s| !s.is_empty()) {
                Some(s) => s,
                None => return CliOutput::err(
                    2,
                    "invalid_args: SignedNitroAttestationDocument JSON must be supplied on stdin",
                ),
            };
            let doc: SignedNitroAttestationDocument = match serde_json::from_str(raw) {
                Ok(d) => d,
                Err(e) => {
                    return CliOutput::err(
                        2,
                        format!(
                            "invalid_args: malformed SignedNitroAttestationDocument JSON ({e})"
                        ),
                    )
                }
            };
            let pin_store = BuildPinStore::from_env(env);
            let policy = match pin_store.load() {
                Ok(p) => p,
                Err(e) => return CliOutput::err(1, e.to_string()),
            };
            let verdict = verify_signed_nitro_document(
                &policy,
                component,
                &doc,
                root_pubkey_hex,
                challenge_nonce,
                target_node_pubkey_hex,
                now_s,
                flag_value(rest, "--reviewer-key"),
                flag_value(rest, "--reviewer-sig"),
                hold_state,
                switching_to_new_build,
            );
            let exit_code = if verdict.approved { 0 } else { 1 };
            let rendered = if want_json {
                format!("{}\n", serde_json::to_string_pretty(&verdict).unwrap())
            } else {
                format!(
                    "decision={:?} approved={} error_code={} reason={}\n",
                    verdict.decision,
                    verdict.approved,
                    verdict.error_code.as_deref().unwrap_or("none"),
                    verdict.reason
                )
            };
            if exit_code == 0 {
                CliOutput::ok(rendered)
            } else {
                CliOutput {
                    exit_code: 1,
                    stdout: if want_json {
                        rendered.clone()
                    } else {
                        String::new()
                    },
                    stderr: if want_json {
                        format!(
                            "{}: {}\n",
                            verdict
                                .error_code
                                .as_deref()
                                .unwrap_or("attestation_refused"),
                            verdict.reason
                        )
                    } else {
                        rendered
                    },
                }
            }
        }
        _ => CliOutput::err(
            2,
            format!("unknown_command: unsupported key-helper subcommand '{subcommand}'"),
        ),
    }
}
