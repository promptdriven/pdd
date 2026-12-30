//! Gate G3 End-to-End & Security Proof Suite for Path A Local-Only Rust Key Helper.
//!
//! Covers every Gate G3 pass criterion + Story criteria 1:1 + RFC 7748 X25519 official vectors +
//! live `ring::agreement::X25519` interop + all Blind-Reviewer hardening invariants +
//! 250-iteration code-bound property fuzzing.

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use chrono::Utc;
use pdd_key_helper::cli::{run_cli, EXPORT_FORBIDDEN_MESSAGE};
use pdd_key_helper::offline::{
    build_quota_table, select_local_seat, LocalSeatQuota, LocalSeatStore, OfflineError,
    OfflineTelemetryGuard, PayerKind, Provider, SeatStatus, SelectSeatRequest, SelectionMode,
};
use pdd_key_helper::pairing::{
    lock_pairing_replay_guard, open_and_store_pairing_envelope, seal_account_for_pairing,
    validate_device_id, x25519_public_from_private, x25519_scalar_mult, DeviceIdentity,
    PairingError, PairingReplayGuard, SealAccountRequest, TrustedPeerRegistry,
};
use pdd_key_helper::pinning::{
    pin_build, require_attestation, sign_build_review_hex, verify_enclave_attestation,
    verify_signed_nitro_document, AttestationDecision, BuildPinPolicy, BuildPinStore, Component,
    HoldState, NitroAttestationInput, NitroAttestationPayload, SignedNitroAttestationDocument,
};
use pdd_key_helper::store::{
    probe_tpm_device, resolve_backend, BackendKind, EphemeralTestBackend, KeyStoreBackend,
    LocalKeyStore, MacOsDataProtectionKeychain, OsKeystoreBackend, Platform, TpmSealedBackend,
    DEFAULT_KEY_HELPER_TEAM_ID, WINDOWS_LINUX_KEYSTORE_WARNING,
};
use ring::agreement::{
    agree_ephemeral, EphemeralPrivateKey, UnparsedPublicKey as RingUnparsed, X25519,
};
use ring::rand::SystemRandom;
use ring::signature::{Ed25519KeyPair, KeyPair};
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};
use tempfile::TempDir;
use zeroize::Zeroizing;

fn key_helper_bin() -> &'static str {
    env!("CARGO_BIN_EXE_pdd-key-helper")
}

fn run_bin(
    args: &[&str],
    stdin_data: Option<&str>,
    extra_env: &[(&str, &str)],
) -> (i32, String, String) {
    let mut cmd = Command::new(key_helper_bin());
    cmd.args(args);
    cmd.stdin(if stdin_data.is_some() {
        Stdio::piped()
    } else {
        Stdio::null()
    });
    cmd.stdout(Stdio::piped());
    cmd.stderr(Stdio::piped());
    // Always point PDD domains at an unroutable local port to prove offline isolation.
    cmd.env("PDD_TELEMETRY", "0");
    cmd.env("PDD_CLOUD_URL", "http://127.0.0.1:1");
    cmd.env("PDD_ACCOUNTS_URL", "http://127.0.0.1:1");
    cmd.env("HTTP_PROXY", "http://127.0.0.1:1");
    cmd.env("HTTPS_PROXY", "http://127.0.0.1:1");
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    let mut child = cmd.spawn().expect("spawn pdd-key-helper binary");
    if let Some(input) = stdin_data {
        let mut stdin = child.stdin.take().expect("open stdin");
        stdin.write_all(input.as_bytes()).expect("write stdin");
    }
    let output = child.wait_with_output().expect("wait for pdd-key-helper");
    (
        output.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

// ============================================================================
// G3.1 — ZERO EXPORT COMMAND & PUBLIC API AUDIT (Binary + Static Source Audit)
// ============================================================================

#[test]
fn g3_zero_export_command_rejected_by_real_binary() {
    let tmp = TempDir::new().unwrap();
    let home = tmp.path().join("empty-kh-home");
    fs::create_dir_all(&home).unwrap();
    let home_str = home.to_str().unwrap();

    let forbidden_invocations: &[&[&str]] = &[
        &["export"],
        &["EXPORT"],
        &["export", "--json"],
        &["dump"],
        &["print"],
        &["show-secret"],
        &["reveal"],
        &["get-secret"],
        &["cat"],
        &["read-secret"],
        &["status", "--raw"],
        &["status", "--show-secret"],
        &["quota", "--reveal"],
        &["store", "--dump"],
        &["status", "--export"],
        &["status", "--print-secret"],
        &["status", "--plaintext"],
        &["status", "--raw=true"],
    ];

    for argv in forbidden_invocations {
        let (code, stdout, stderr) = run_bin(argv, None, &[("PDD_KEY_HELPER_HOME", home_str)]);
        assert_eq!(
            code, 2,
            "expected exit 2 for forbidden argv {argv:?}, got {code} (stderr={stderr})"
        );
        assert!(
            stdout.is_empty(),
            "stdout must stay empty for forbidden argv {argv:?}, got {stdout}"
        );
        assert_eq!(
            stderr.trim(),
            EXPORT_FORBIDDEN_MESSAGE,
            "unexpected stderr for {argv:?}"
        );
    }

    // Low #3: Confirm home directory remains completely empty (zero side effects on export refusal).
    let entries: Vec<_> = fs::read_dir(&home).unwrap().collect();
    assert!(
        entries.is_empty(),
        "export refusal must not touch or create files in PDD_KEY_HELPER_HOME"
    );
}

#[test]
fn g3_static_source_audit_confirms_zero_export_api() {
    let src_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let forbidden_patterns = [
        "pub fn export",
        "pub fn dump",
        "pub fn reveal",
        "pub fn show_secret",
        "pub fn read_secret",
        "pub fn get_raw_secret",
        "pub fn open_pairing_envelope",
        "pub fn seal_pairing_envelope",
        "pub struct PairingCredentialPayload",
        "pub secret:",
        "\"export\" =>",
        "\"dump\" =>",
        "\"reveal\" =>",
        "\"show-secret\" =>",
    ];
    for entry in fs::read_dir(&src_dir).expect("read src dir") {
        let path = entry.unwrap().path();
        if path.extension().and_then(|s| s.to_str()) != Some("rs") {
            continue;
        }
        let body = fs::read_to_string(&path).unwrap();
        for pat in forbidden_patterns {
            assert!(
                !body.contains(pat),
                "forbidden export / secret-leak pattern `{pat}` found in {}",
                path.display()
            );
        }
    }
}

// ============================================================================
// G3.2 — Platform Backends, Compile-Time Team ID, Win/Linux Warning, TPM, Symlinks
// ============================================================================

#[test]
fn g3_platform_backends_isolation_warning_tpm_and_symlink_refusal() {
    let tmp = TempDir::new().unwrap();
    let home = tmp.path().join("kh");

    // 1. macOS Data Protection Keychain descriptor uses compile-time Team ID only
    let mac = MacOsDataProtectionKeychain::new(home.join("mac")).unwrap();
    let mac_cfg = mac.backend_config();
    assert_eq!(
        mac_cfg.backend_kind,
        BackendKind::MacosDataProtectionKeychain
    );
    assert_eq!(mac_cfg.team_id.as_deref(), Some(DEFAULT_KEY_HELPER_TEAM_ID));
    assert_eq!(
        mac_cfg.access_group.as_deref(),
        Some("KEY_HELPER_TEAM_ID.ai.promptdriven.key-helper")
    );
    assert!(mac_cfg.data_protection_keychain);
    assert_eq!(
        mac_cfg.accessible.as_deref(),
        Some("after_first_unlock_this_device_only")
    );
    assert!(mac_cfg.security_warning.is_none());
    assert!(!mac_cfg.export_supported);

    // 2. Windows & Linux honest OS keystore warning + zero secret leakage on disk/stdout
    for plat in [Platform::Windows, Platform::Linux] {
        let os_store = OsKeystoreBackend::new(home.join(plat.as_str()), plat).unwrap();
        assert_eq!(
            os_store.backend_config().security_warning.as_deref(),
            Some(WINDOWS_LINUX_KEYSTORE_WARNING)
        );
        let sentinel = "SYNTH_LOCAL_ONLY_TOKEN_NEVER_LEAK_4422";
        let receipt = os_store
            .store_secret("acc-1", "codex", Zeroizing::new(sentinel.to_string()))
            .unwrap();
        assert!(receipt.stored);
        assert!(receipt.stored_locally_only);
        assert!(!receipt.export_supported);
        assert_eq!(
            receipt.security_warning.as_deref(),
            Some(WINDOWS_LINUX_KEYSTORE_WARNING)
        );
        assert!(os_store.has_secret("acc-1").unwrap());
        let disk_raw =
            fs::read_to_string(home.join(plat.as_str()).join("os-keystore.sealed.json")).unwrap();
        assert!(
            !disk_raw.contains(sentinel),
            "plaintext secret must never appear on disk in sealed container"
        );
    }

    // 3. TPM 2.0 fail-closed: regular files AND /dev/null MUST NOT spoof /dev/tpmrm0 on Linux!
    let fake_regular_tpm = tmp.path().join("fake-tpmrm0");
    fs::write(&fake_regular_tpm, b"not-a-tpm").unwrap();
    #[cfg(target_os = "linux")]
    {
        assert!(
            !probe_tpm_device(&fake_regular_tpm),
            "regular file must NOT pass Linux TPM char-device probe"
        );
        assert!(
            !probe_tpm_device(Path::new("/dev/null")),
            "/dev/null must NOT spoof Linux /dev/tpmrm0"
        );
    }
    let missing_tpm = tmp.path().join("nonexistent-tpmrm0");
    let err = TpmSealedBackend::new(
        home.join("tpm-fail"),
        Platform::Linux,
        Some(&missing_tpm),
        None,
    )
    .err()
    .expect("missing TPM device must fail closed");
    assert_eq!(err.code(), "tpm_unavailable");

    // 4. TPM 2.0 sealed container works when TPM availability is confirmed (test override)
    let tpm_store = TpmSealedBackend::new(
        home.join("tpm-ok"),
        Platform::Linux,
        Some(Path::new("/dev/tpmrm0")),
        Some(true),
    )
    .unwrap();
    assert_eq!(
        tpm_store.backend_config().backend_kind,
        BackendKind::TpmSealed
    );
    assert!(tpm_store.backend_config().security_warning.is_none());
    let receipt = tpm_store
        .store_secret(
            "acc-tpm",
            "codex",
            Zeroizing::new("SYNTH_TPM_SECRET_7799".to_string()),
        )
        .unwrap();
    assert!(receipt.stored);
    assert!(tpm_store.has_secret("acc-tpm").unwrap());
    let tpm_disk = fs::read_to_string(home.join("tpm-ok").join("tpm-sealed.vault.json")).unwrap();
    assert!(tpm_disk.contains("pdd.tpm-sealed.v1"));
    assert!(!tpm_disk.contains("SYNTH_TPM_SECRET_7799"));

    // 5. Real binary CLI test: `--tpm` fails closed on host without /dev/tpmrm0 (Low #3)
    if !Path::new("/dev/tpmrm0").exists() {
        let (code, stdout, stderr) = run_bin(
            &["status", "--tpm", "--json"],
            None,
            &[(
                "PDD_KEY_HELPER_HOME",
                home.join("tpm-cli").to_str().unwrap(),
            )],
        );
        assert_eq!(
            code, 1,
            "real binary --tpm must fail closed without /dev/tpmrm0"
        );
        assert!(stdout.is_empty());
        assert!(stderr.contains("tpm_unavailable"), "stderr={stderr}");
    }

    // 6. Symlink refusal (both leaf symlink AND ancestor symlink!) + 0600 file permissions
    #[cfg(unix)]
    {
        use std::os::unix::fs::{symlink, PermissionsExt};
        let meta = fs::metadata(home.join("tpm-ok").join("tpm-sealed.vault.json")).unwrap();
        assert_eq!(meta.permissions().mode() & 0o777, 0o600);

        let sym_dir = tmp.path().join("sym-home");
        symlink(tmp.path(), &sym_dir).unwrap();
        let sym_store = OsKeystoreBackend::new(sym_dir.clone(), Platform::Linux).unwrap();
        let sym_err = sym_store
            .store_secret("acc-sym", "codex", Zeroizing::new("secret".to_string()))
            .expect_err("symlinked keystore dir must be refused");
        assert_eq!(sym_err.code(), "symlink_refused");

        // Ancestor symlink test: `sym-home/nested-vault` has a user-owned symlink ancestor!
        let nested_via_sym =
            OsKeystoreBackend::new(sym_dir.join("nested-vault"), Platform::Linux).unwrap();
        let anc_err = nested_via_sym
            .store_secret("acc-anc", "codex", Zeroizing::new("secret".to_string()))
            .expect_err("ancestor symlink under user dir must be refused");
        assert_eq!(anc_err.code(), "symlink_refused");
    }

    // 7. Real binary CLI: macOS Team ID cannot be overridden by runtime PDD_KEY_HELPER_TEAM_ID
    let cli_home = tmp.path().join("cli-home");
    let (code, stdout, _) = run_bin(
        &["status", "--json"],
        None,
        &[
            ("PDD_KEY_HELPER_HOME", cli_home.to_str().unwrap()),
            ("PDD_KEY_HELPER_PLATFORM", "macos"),
            ("PDD_KEY_HELPER_TEAM_ID", "ATTACKER_TEAM_OVERRIDE"),
        ],
    );
    assert_eq!(code, 0);
    let parsed: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(
        parsed["backend"]["backend_kind"],
        "macos_data_protection_keychain"
    );
    assert_eq!(
        parsed["backend"]["access_group"],
        "KEY_HELPER_TEAM_ID.ai.promptdriven.key-helper"
    );
    assert_eq!(parsed["security_warning"], Value::Null);
    assert_eq!(parsed["export_supported"], false);

    let sentinel = "SYNTH_CLI_STDIN_SECRET_8833";
    let (code, stdout, stderr) = run_bin(
        &[
            "store",
            "--provider",
            "codex",
            "--label",
            "local-main",
            "--payer",
            "personal_subscription",
            "--json",
        ],
        Some(sentinel),
        &[
            ("PDD_KEY_HELPER_HOME", cli_home.to_str().unwrap()),
            ("PDD_KEY_HELPER_PLATFORM", "linux"),
        ],
    );
    assert_eq!(code, 0, "stderr={stderr}");
    assert!(!stdout.contains(sentinel));
    assert!(!stderr.contains(sentinel));
    let parsed: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(parsed["security_warning"], WINDOWS_LINUX_KEYSTORE_WARNING);
    assert_eq!(parsed["stored_locally_only"], true);
    let seats_disk = fs::read_to_string(cli_home.join("seats.json")).unwrap();
    assert!(!seats_disk.contains(sentinel));
}

// ============================================================================
// G3.3 — Offline Local Boundary (PDD_TELEMETRY=0 + Blocked PDD Domains + Low #2)
// ============================================================================

#[test]
fn g3_offline_local_work_runs_with_pdd_blocked_and_zero_telemetry() {
    let tmp = TempDir::new().unwrap();
    let home = tmp.path();
    let seat_store = LocalSeatStore::in_home(home);
    seat_store
        .save(&[
            LocalSeatQuota {
                account_id: "acc-cool".into(),
                provider: Provider::Codex,
                label: "personal-cool".into(),
                payer_kind: PayerKind::PersonalSubscription,
                status: SeatStatus::Cooling,
                five_hour_used_percent: 100.0,
                weekly_used_percent: 80.0,
                five_hour_reset_at: Some("2026-12-30T14:00:00Z".into()),
                weekly_reset_at: Some("2027-01-03T00:00:00Z".into()),
                awake_reset_pending: true,
                pinned: false,
                auto_switch_enabled: true,
                stored_locally_only: true,
            },
            LocalSeatQuota {
                account_id: "acc-backup".into(),
                provider: Provider::Codex,
                label: "personal-backup".into(),
                payer_kind: PayerKind::PersonalSubscription,
                status: SeatStatus::Ready,
                five_hour_used_percent: 15.0,
                weekly_used_percent: 25.0,
                five_hour_reset_at: Some("2026-12-30T16:00:00Z".into()),
                weekly_reset_at: Some("2027-01-04T00:00:00Z".into()),
                awake_reset_pending: false,
                pinned: false,
                auto_switch_enabled: true,
                stored_locally_only: true,
            },
            LocalSeatQuota {
                account_id: "acc-paid".into(),
                provider: Provider::Codex,
                label: "paid-api".into(),
                payer_kind: PayerKind::PaidApi,
                status: SeatStatus::Ready,
                five_hour_used_percent: 0.0,
                weekly_used_percent: 2.0,
                five_hour_reset_at: None,
                weekly_reset_at: None,
                awake_reset_pending: false,
                pinned: false,
                auto_switch_enabled: true,
                stored_locally_only: true,
            },
            // Two cooling personal Claude seats + one ready paid Claude seat (Low #2 regression!)
            LocalSeatQuota {
                account_id: "acc-claude-cool-1".into(),
                provider: Provider::Claude,
                label: "claude-personal-1".into(),
                payer_kind: PayerKind::PersonalSubscription,
                status: SeatStatus::Cooling,
                five_hour_used_percent: 100.0,
                weekly_used_percent: 70.0,
                five_hour_reset_at: Some("2026-12-30T15:00:00Z".into()),
                weekly_reset_at: Some("2027-01-02T00:00:00Z".into()),
                awake_reset_pending: true,
                pinned: false,
                auto_switch_enabled: true,
                stored_locally_only: true,
            },
            LocalSeatQuota {
                account_id: "acc-claude-cool-2".into(),
                provider: Provider::Claude,
                label: "claude-personal-2".into(),
                payer_kind: PayerKind::PersonalSubscription,
                status: SeatStatus::Cooling,
                five_hour_used_percent: 100.0,
                weekly_used_percent: 75.0,
                five_hour_reset_at: Some("2026-12-30T16:00:00Z".into()),
                weekly_reset_at: Some("2027-01-02T00:00:00Z".into()),
                awake_reset_pending: true,
                pinned: false,
                auto_switch_enabled: true,
                stored_locally_only: true,
            },
            LocalSeatQuota {
                account_id: "acc-claude-paid".into(),
                provider: Provider::Claude,
                label: "claude-paid".into(),
                payer_kind: PayerKind::PaidApi,
                status: SeatStatus::Ready,
                five_hour_used_percent: 0.0,
                weekly_used_percent: 5.0,
                five_hour_reset_at: None,
                weekly_reset_at: None,
                awake_reset_pending: false,
                pinned: false,
                auto_switch_enabled: true,
                stored_locally_only: true,
            },
        ])
        .unwrap();

    // 1. Quota table + awake-machine reset visibility via real binary with blocked PDD host
    let (code, stdout, stderr) = run_bin(
        &["quota", "--provider", "codex", "--json"],
        None,
        &[("PDD_KEY_HELPER_HOME", home.to_str().unwrap())],
    );
    assert_eq!(code, 0, "stderr={stderr}");
    let q: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(q["offline_only"], true);
    assert_eq!(q["telemetry_disabled"], true);
    assert_eq!(q["telemetry_calls"], 0);
    assert_eq!(q["seats"][0]["awake_reset_visible"], true);
    assert_eq!(q["seats"][0]["next_reset_at"], "2026-12-30T14:00:00Z");

    // 2. Optimizer auto-switches within same payer_kind (picks personal-backup 25% over paid-api 2%!)
    let (code, stdout, stderr) = run_bin(
        &[
            "select",
            "--provider",
            "codex",
            "--current",
            "acc-cool",
            "--json",
        ],
        None,
        &[("PDD_KEY_HELPER_HOME", home.to_str().unwrap())],
    );
    assert_eq!(code, 0, "stderr={stderr}");
    let sel: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(sel["selected_account_id"], "acc-backup");
    assert_eq!(sel["payer_kind"], "personal_subscription");
    assert_eq!(sel["mode"], "auto_switched");
    assert_eq!(sel["telemetry_calls"], 0);

    // 3. Low #2: Refuses silent payer switch EVEN when --current is omitted & 2 cooling personal seats exist!
    let (code, stdout, stderr) = run_bin(
        &["select", "--provider", "claude", "--json"],
        None,
        &[("PDD_KEY_HELPER_HOME", home.to_str().unwrap())],
    );
    assert_eq!(code, 1);
    assert!(stdout.is_empty());
    assert!(
        stderr.contains("payer_switch_refused"),
        "expected payer_switch_refused with 2 cooling personal seats and omitted --current, got {stderr}"
    );

    // 4. Manual --override explicitly crosses payer boundary when user commands it
    let (code, stdout, stderr) = run_bin(
        &[
            "select",
            "--provider",
            "claude",
            "--override",
            "claude-paid",
            "--json",
        ],
        None,
        &[("PDD_KEY_HELPER_HOME", home.to_str().unwrap())],
    );
    assert_eq!(code, 0, "stderr={stderr}");
    let ov: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(ov["selected_account_id"], "acc-claude-paid");
    assert_eq!(ov["mode"], "override");

    // 5. Manual --pin locks cooling seat and subsequent select retains it without auto-switching
    let (code, stdout, _) = run_bin(
        &[
            "select",
            "--provider",
            "codex",
            "--pin",
            "personal-cool",
            "--json",
        ],
        None,
        &[("PDD_KEY_HELPER_HOME", home.to_str().unwrap())],
    );
    assert_eq!(code, 0);
    let pinned: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(pinned["pinned"], true);
    assert_eq!(pinned["mode"], "pinned");

    let (code, stdout, _) = run_bin(
        &["select", "--provider", "codex", "--json"],
        None,
        &[("PDD_KEY_HELPER_HOME", home.to_str().unwrap())],
    );
    assert_eq!(code, 0);
    let kept: Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(kept["selected_account_id"], "acc-cool");
    assert_eq!(kept["mode"], "pinned");
}

// ============================================================================
// G3.4 — RFC 7748 Official X25519 Test Vectors & Live ring::agreement Interop
// ============================================================================

#[test]
fn g3_x25519_rfc7748_vectors_and_ring_interop() {
    let scalar1: [u8; 32] =
        hex::decode("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
            .unwrap()
            .try_into()
            .unwrap();
    let u1: [u8; 32] =
        hex::decode("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c")
            .unwrap()
            .try_into()
            .unwrap();
    assert_eq!(
        hex::encode(x25519_scalar_mult(&scalar1, &u1).as_slice()),
        "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"
    );

    let scalar2: [u8; 32] =
        hex::decode("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d")
            .unwrap()
            .try_into()
            .unwrap();
    let u2: [u8; 32] =
        hex::decode("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493")
            .unwrap()
            .try_into()
            .unwrap();
    assert_eq!(
        hex::encode(x25519_scalar_mult(&scalar2, &u2).as_slice()),
        "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957"
    );

    let mut k = [0u8; 32];
    k[0] = 9;
    let mut u = k;
    let out1 = *x25519_scalar_mult(&k, &u);
    assert_eq!(
        hex::encode(out1),
        "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"
    );
    u = k;
    k = out1;
    for _ in 1..1000 {
        let next = *x25519_scalar_mult(&k, &u);
        u = k;
        k = next;
    }
    assert_eq!(
        hex::encode(k),
        "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"
    );

    let alice_priv: [u8; 32] =
        hex::decode("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
            .unwrap()
            .try_into()
            .unwrap();
    let bob_priv: [u8; 32] =
        hex::decode("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
            .unwrap()
            .try_into()
            .unwrap();
    let alice_pub = x25519_public_from_private(&alice_priv);
    let bob_pub = x25519_public_from_private(&bob_priv);
    assert_eq!(
        hex::encode(alice_pub),
        "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
    );
    assert_eq!(
        hex::encode(bob_pub),
        "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
    );
    let shared_a = x25519_scalar_mult(&alice_priv, &bob_pub);
    let shared_b = x25519_scalar_mult(&bob_priv, &alice_pub);
    assert_eq!(*shared_a, *shared_b);
    assert_eq!(
        hex::encode(shared_a.as_slice()),
        "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"
    );

    let rng = SystemRandom::new();
    let ring_priv = EphemeralPrivateKey::generate(&X25519, &rng).unwrap();
    let ring_pub_bytes: [u8; 32] = ring_priv
        .compute_public_key()
        .unwrap()
        .as_ref()
        .try_into()
        .unwrap();
    let our_shared = x25519_scalar_mult(&bob_priv, &ring_pub_bytes);
    let ring_shared = agree_ephemeral(
        ring_priv,
        &RingUnparsed::new(&X25519, bob_pub),
        |material| material.to_vec(),
    )
    .unwrap();
    assert_eq!(
        our_shared.as_slice(),
        ring_shared.as_slice(),
        "RFC 7748 X25519 must interoperate byte-for-byte with ring::agreement::X25519"
    );
}

// ============================================================================
// G3.5 — Zero-Export Pairing, Trusted Peers, Path-Traversal, Payer Preservation, MITM
// ============================================================================

#[test]
fn g3_pairing_ciphertext_only_and_all_mitm_vectors_rejected() {
    let sender = DeviceIdentity::generate("dev-mac-1", "MacBook Pro", Platform::Macos).unwrap();
    let recipient = DeviceIdentity::generate("dev-linux-1", "Linux Box", Platform::Linux).unwrap();
    let attacker = DeviceIdentity::generate("dev-mitm-9", "Attacker", Platform::Linux).unwrap();

    let sender_pub = sender.public_enrollment();
    let recipient_pub = recipient.public_enrollment();
    let attacker_pub = attacker.public_enrollment();

    // Seed credential strictly inside LocalKeyStore::Ephemeral (zero public secret export!).
    let sender_store = LocalKeyStore::Ephemeral(EphemeralTestBackend::new(Platform::Macos));
    let sentinel_secret = "SYNTH_REFRESH_TOKEN_CODEX_909090";
    sender_store
        .store_secret(
            "local-codex-main",
            "codex",
            Zeroizing::new(sentinel_secret.to_string()),
        )
        .unwrap();

    let sealed = seal_account_for_pairing(
        &sender_store,
        &SealAccountRequest {
            sender: &sender,
            recipient_public: &recipient_pub,
            session_id: "sess-g3-001",
            account_id: "local-codex-main",
            provider: "codex",
            label: "main",
            payer_kind: PayerKind::PaidApi,
            ttl_seconds: 300,
            now_s: 1_798_632_000,
        },
    )
    .unwrap();
    assert_eq!(sealed.sas_code.len(), 6);
    assert!(sealed.sas_code.chars().all(|c| c.is_ascii_digit()));

    let relay_wire = serde_json::to_string(&sealed.envelope).unwrap();
    assert!(
        !relay_wire.contains(sentinel_secret),
        "relay envelope must NEVER contain plaintext secret bytes"
    );

    let now_ok = 1_798_632_050;
    let store = EphemeralTestBackend::new(Platform::Linux);
    let mut replay_guard = PairingReplayGuard::new();

    // MITM 1: Swapped ephemeral_pubkey_b64
    {
        let mut tampered = sealed.envelope.clone();
        tampered.ephemeral_pubkey_b64 = attacker_pub.kx_pubkey_b64.clone();
        let err = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &tampered,
            Some(&sealed.sas_code),
            now_ok,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err.code(), "pairing_mitm_rejected");
        assert!(!store.has_secret("local-codex-main").unwrap());
    }

    // MITM 2: Swapped recipient_kx_pubkey
    {
        let mut fake_recipient_pub = recipient_pub.clone();
        fake_recipient_pub.kx_pubkey_b64 = attacker_pub.kx_pubkey_b64.clone();
        let bad_sealed = seal_account_for_pairing(
            &sender_store,
            &SealAccountRequest {
                sender: &sender,
                recipient_public: &fake_recipient_pub,
                session_id: "sess-g3-mitm-rkx",
                account_id: "local-codex-main",
                provider: "codex",
                label: "main",
                payer_kind: PayerKind::PaidApi,
                ttl_seconds: 300,
                now_s: 1_798_632_000,
            },
        )
        .unwrap();
        let err = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &bad_sealed.envelope,
            None,
            now_ok,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err.code(), "pairing_mitm_rejected");
    }

    // MITM 3: Forged sender_signing_pubkey
    {
        let forged_sender =
            DeviceIdentity::generate("dev-mac-1", "Forged", Platform::Linux).unwrap();
        let forged = seal_account_for_pairing(
            &sender_store,
            &SealAccountRequest {
                sender: &forged_sender,
                recipient_public: &recipient_pub,
                session_id: "sess-g3-mitm-forged",
                account_id: "local-codex-main",
                provider: "codex",
                label: "main",
                payer_kind: PayerKind::PaidApi,
                ttl_seconds: 300,
                now_s: 1_798_632_000,
            },
        )
        .unwrap();
        let err = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &forged.envelope,
            None,
            now_ok,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err.code(), "pairing_mitm_rejected");
    }

    // MITM 4: Mutated ciphertext body byte -> aead_open_failed
    {
        let mut tampered = sealed.envelope.clone();
        let mut ct = B64.decode(&tampered.ciphertext_b64).unwrap();
        ct[0] ^= 0x01;
        tampered.ciphertext_b64 = B64.encode(ct);
        let err = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &tampered,
            Some(&sealed.sas_code),
            now_ok,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err.code(), "aead_open_failed");
    }

    // MITM 5: Mutated AEAD tag byte -> signature_invalid BEFORE decrypt
    {
        let mut tampered = sealed.envelope.clone();
        let mut ct = B64.decode(&tampered.ciphertext_b64).unwrap();
        let last = ct.len() - 1;
        ct[last] ^= 0x80;
        tampered.ciphertext_b64 = B64.encode(ct);
        let err = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &tampered,
            Some(&sealed.sas_code),
            now_ok,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err.code(), "signature_invalid");
    }

    // MITM 6: Mutated aad_hash_hex
    {
        let mut tampered = sealed.envelope.clone();
        tampered.aad_hash_hex = "0".repeat(64);
        let err = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &tampered,
            Some(&sealed.sas_code),
            now_ok,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err.code(), "pairing_mitm_rejected");
    }

    // MITM 7: Expired envelope, stripped outer created_at_s, AND inflated outer ttl_seconds!
    {
        let err = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &sealed.envelope,
            Some(&sealed.sas_code),
            1_798_632_301,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err.code(), "pairing_expired");

        let mut stripped = sealed.envelope.clone();
        stripped.created_at_s = None;
        let err2 = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &stripped,
            Some(&sealed.sas_code),
            1_798_632_301,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err2.code(), "pairing_expired");

        // Outer TTL inflation (300 -> 3600) MUST be rejected by inner TTL equality check!
        let mut inflated = sealed.envelope.clone();
        inflated.ttl_seconds = 3600;
        let err3 = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &inflated,
            Some(&sealed.sas_code),
            now_ok,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err3.code(), "pairing_expired");
    }

    // MITM 8: Mismatched human SAS code
    {
        let wrong_sas = if sealed.sas_code == "000000" {
            "999999"
        } else {
            "000000"
        };
        let err = open_and_store_pairing_envelope(
            &store,
            &recipient,
            &sender_pub,
            &sealed.envelope,
            Some(wrong_sas),
            now_ok,
            &mut replay_guard,
        )
        .unwrap_err();
        assert_eq!(err.code(), "pairing_sas_mismatch");
        assert!(!store.has_secret("local-codex-main").unwrap());
    }

    // Authentic open with matching SAS succeeds, stores locally, and preserves authenticated payer_kind!
    let receipt = open_and_store_pairing_envelope(
        &store,
        &recipient,
        &sender_pub,
        &sealed.envelope,
        Some(&sealed.sas_code),
        now_ok,
        &mut replay_guard,
    )
    .unwrap();
    assert!(receipt.ok);
    assert!(receipt.stored_locally);
    assert_eq!(receipt.sas_code, sealed.sas_code);
    assert_eq!(receipt.payer_kind, PayerKind::PaidApi);
    assert!(store.has_secret("local-codex-main").unwrap());

    // MITM 9: Replay of consumed session_id unconditionally rejected!
    let replay_err = open_and_store_pairing_envelope(
        &store,
        &recipient,
        &sender_pub,
        &sealed.envelope,
        Some(&sealed.sas_code),
        now_ok,
        &mut replay_guard,
    )
    .unwrap_err();
    assert_eq!(replay_err.code(), "pairing_replay_rejected");

    // Path traversal validation (Fix 5)
    for bad_id in ["x/../../escaped", "../escape", "a\\b", "", &"a".repeat(129)] {
        assert_eq!(
            validate_device_id(bad_id).unwrap_err().code(),
            "invalid_device_id",
            "bad device_id {bad_id:?} must be rejected"
        );
    }

    // Full real binary CLI round-trip with TrustedPeerRegistry, encrypted device identity,
    // path-traversal refusal, and authenticated PaidApi payer preservation!
    let outer_tmp = TempDir::new().unwrap();
    let dev_a_home = outer_tmp.path().join("dev-a-home");
    let dev_b_home = outer_tmp.path().join("dev-b-home");
    fs::create_dir_all(&dev_a_home).unwrap();
    fs::create_dir_all(&dev_b_home).unwrap();

    // Path traversal via real CLI binary fails with exit 2 and writes ZERO escaped files!
    let (c, _, e) = run_bin(
        &[
            "pair-enroll",
            "--device-id",
            "x/../../escaped",
            "--label",
            "Evil",
        ],
        None,
        &[("PDD_KEY_HELPER_HOME", dev_a_home.to_str().unwrap())],
    );
    assert_eq!(c, 2);
    assert!(e.contains("invalid_device_id"), "stderr={e}");
    assert!(!outer_tmp.path().join("escaped.key.json").exists());

    // Enroll Device A & Device B (private keys encrypted at rest with pdd.device-identity.v1!)
    let (c, dev_a_pub_json, e) = run_bin(
        &["pair-enroll", "--device-id", "dev-a", "--label", "LaptopA"],
        None,
        &[("PDD_KEY_HELPER_HOME", dev_a_home.to_str().unwrap())],
    );
    assert_eq!(c, 0, "stderr={e}");
    let dev_a_disk = fs::read_to_string(dev_a_home.join("device-dev-a.key.json")).unwrap();
    assert!(dev_a_disk.contains("pdd.device-identity.v1"));
    assert!(!dev_a_disk.contains("signing_seed_b64"));
    assert!(!dev_a_disk.contains("kx_privkey_b64"));

    let (c, dev_b_pub_json, e) = run_bin(
        &["pair-enroll", "--device-id", "dev-b", "--label", "LaptopB"],
        None,
        &[("PDD_KEY_HELPER_HOME", dev_b_home.to_str().unwrap())],
    );
    assert_eq!(c, 0, "stderr={e}");

    // Store a PAID_API login on Device A
    let cli_secret = "SYNTH_E2E_CLI_PAIR_PAID_API_5511";
    let (c, _, e) = run_bin(
        &[
            "store",
            "--provider",
            "codex",
            "--label",
            "api-work",
            "--payer",
            "paid_api",
            "--account-id",
            "acc-paid-work",
            "--json",
        ],
        Some(cli_secret),
        &[("PDD_KEY_HELPER_HOME", dev_a_home.to_str().unwrap())],
    );
    assert_eq!(c, 0, "stderr={e}");

    // Fix 1: pair-seal to UNTRUSTED recipient MUST fail closed with recipient_not_trusted!
    let (c, _, e) = run_bin(
        &[
            "pair-seal",
            "--session",
            "sess-untrusted",
            "--sender",
            "dev-a",
            "--recipient",
            "dev-b",
            "--account",
            "acc-paid-work",
            "--ttl",
            "300",
        ],
        None,
        &[("PDD_KEY_HELPER_HOME", dev_a_home.to_str().unwrap())],
    );
    assert_eq!(c, 1);
    assert!(e.contains("recipient_not_trusted"), "stderr={e}");

    // Register Device B in Device A's local trusted peer registry (pair-trust)
    let (c, _, e) = run_bin(
        &["pair-trust", "--json"],
        Some(&dev_b_pub_json),
        &[("PDD_KEY_HELPER_HOME", dev_a_home.to_str().unwrap())],
    );
    assert_eq!(c, 0, "stderr={e}");
    let _ = TrustedPeerRegistry::load(&dev_a_home).unwrap();

    // Now pair-seal succeeds strictly using local TrustedPeerRegistry (no --recipient-pub-json!)
    let (c, sealed_json, e) = run_bin(
        &[
            "pair-seal",
            "--session",
            "sess-cli-e2e-1",
            "--sender",
            "dev-a",
            "--recipient",
            "dev-b",
            "--account",
            "acc-paid-work",
            "--ttl",
            "300",
            "--json",
        ],
        None,
        &[("PDD_KEY_HELPER_HOME", dev_a_home.to_str().unwrap())],
    );
    assert_eq!(c, 0, "stderr={e}");
    assert!(!sealed_json.contains(cli_secret));
    let sealed_val: Value = serde_json::from_str(&sealed_json).unwrap();
    let sas = sealed_val["sas_code"].as_str().unwrap().to_string();
    let env_json = serde_json::to_string(&sealed_val["envelope"]).unwrap();

    // pair-open on Device B BEFORE trusting Device A MUST fail closed with sender_not_trusted!
    let (c, _, e) = run_bin(
        &[
            "pair-open",
            "--session",
            "sess-cli-e2e-1",
            "--recipient",
            "dev-b",
            "--sas",
            &sas,
            "--json",
        ],
        Some(&env_json),
        &[("PDD_KEY_HELPER_HOME", dev_b_home.to_str().unwrap())],
    );
    assert_eq!(c, 1);
    assert!(e.contains("sender_not_trusted"), "stderr={e}");

    // Register Device A in Device B's trusted peer registry
    let (c, _, e) = run_bin(
        &["pair-trust", "--json"],
        Some(&dev_a_pub_json),
        &[("PDD_KEY_HELPER_HOME", dev_b_home.to_str().unwrap())],
    );
    assert_eq!(c, 0, "stderr={e}");

    // pair-open with mismatched --session fails closed!
    let (c, _, e) = run_bin(
        &[
            "pair-open",
            "--session",
            "wrong-session-id",
            "--recipient",
            "dev-b",
            "--sas",
            &sas,
            "--json",
        ],
        Some(&env_json),
        &[("PDD_KEY_HELPER_HOME", dev_b_home.to_str().unwrap())],
    );
    assert_eq!(c, 1);
    assert!(e.contains("pairing_mitm_rejected"), "stderr={e}");

    // Authentic pair-open succeeds, locks replay guard, preserves PaidApi payer_kind, never echoes secret!
    let (c, opened_json, e) = run_bin(
        &[
            "pair-open",
            "--session",
            "sess-cli-e2e-1",
            "--recipient",
            "dev-b",
            "--sas",
            &sas,
            "--json",
        ],
        Some(&env_json),
        &[("PDD_KEY_HELPER_HOME", dev_b_home.to_str().unwrap())],
    );
    assert_eq!(c, 0, "stderr={e}");
    assert!(!opened_json.contains(cli_secret));
    assert!(!e.contains(cli_secret));
    let opened_val: Value = serde_json::from_str(&opened_json).unwrap();
    assert_eq!(opened_val["stored_locally"], true);
    assert_eq!(opened_val["sas_code"], sas);
    assert_eq!(opened_val["payer_kind"], "paid_api");
    assert!(dev_b_home.join("pairing-consumed.lock").exists());
    {
        let _lock_check = lock_pairing_replay_guard(&dev_b_home).unwrap();
    }

    // Fix 4: Verify paired PaidApi seat on Device B CANNOT be silently auto-switched from PersonalSubscription!
    let b_seat_store = LocalSeatStore::in_home(&dev_b_home);
    let mut b_seats = b_seat_store.load().unwrap();
    assert_eq!(b_seats.len(), 1);
    assert_eq!(b_seats[0].payer_kind, PayerKind::PaidApi);
    b_seats.push(LocalSeatQuota {
        account_id: "acc-b-personal".into(),
        provider: Provider::Codex,
        label: "b-personal".into(),
        payer_kind: PayerKind::PersonalSubscription,
        status: SeatStatus::Cooling,
        five_hour_used_percent: 100.0,
        weekly_used_percent: 80.0,
        five_hour_reset_at: Some("2026-12-30T15:00:00Z".into()),
        weekly_reset_at: None,
        awake_reset_pending: true,
        pinned: false,
        auto_switch_enabled: true,
        stored_locally_only: true,
    });
    b_seat_store.save(&b_seats).unwrap();
    let (c, _, e) = run_bin(
        &[
            "select",
            "--provider",
            "codex",
            "--current",
            "acc-b-personal",
            "--json",
        ],
        None,
        &[("PDD_KEY_HELPER_HOME", dev_b_home.to_str().unwrap())],
    );
    assert_eq!(c, 1);
    assert!(
        e.contains("payer_switch_refused"),
        "paired paid_api seat must NOT silently accept auto-switch from personal_subscription; stderr={e}"
    );

    // Replaying same envelope through CLI binary MUST fail!
    let (c, _, e) = run_bin(
        &[
            "pair-open",
            "--session",
            "sess-cli-e2e-1",
            "--recipient",
            "dev-b",
            "--sas",
            &sas,
            "--json",
        ],
        Some(&env_json),
        &[("PDD_KEY_HELPER_HOME", dev_b_home.to_str().unwrap())],
    );
    assert_eq!(c, 1);
    assert!(e.contains("pairing_replay_rejected"), "stderr={e}");
}

// ============================================================================
// G3.6 — Personal Build Pinning, Real Crypto CLI verify-attestation, Overflow Safety
// ============================================================================

#[test]
fn g3_personal_build_pinning_and_fresh_nitro_attestation() {
    let tmp = TempDir::new().unwrap();
    let pin_path = tmp.path().join("build-pinning.json");
    let store = BuildPinStore::new(pin_path.clone());

    let nitro_root_seed = [0x42u8; 32];
    let nitro_kp = Ed25519KeyPair::from_seed_unchecked(&nitro_root_seed).unwrap();
    let nitro_root_pub_hex = hex::encode(nitro_kp.public_key().as_ref());

    let reviewer_seed = [0x77u8; 32];
    let pcr0 = "a".repeat(96);
    let wrong_pcr0 = "b".repeat(96);
    let node_pub = "2".repeat(64);
    let evil_node_pub = "3".repeat(64);
    let now_s = Utc::now().timestamp();

    let make_doc = |pcr0_val: &str, nonce: &str, ts: i64, node_pk: &str| {
        let mut pcrs = BTreeMap::new();
        pcrs.insert(0u8, pcr0_val.to_string());
        let payload = NitroAttestationPayload {
            module_id: "i-0123456789abcdef0-enc01".into(),
            timestamp_s: ts,
            digest: "SHA384".into(),
            pcrs,
            public_key_hex: node_pk.to_string(),
            nonce: nonce.to_string(),
        };
        SignedNitroAttestationDocument::sign_for_test_or_enclave(&payload, &nitro_root_seed)
            .unwrap()
    };

    // 1. SILENCE NEVER APPROVES A NEW BUILD!
    let empty_policy = store.load().unwrap();
    let fresh_doc = make_doc(&pcr0, "nonce-1", now_s - 10, &node_pub);
    let check = verify_signed_nitro_document(
        &empty_policy,
        Component::Gateway,
        &fresh_doc,
        &nitro_root_pub_hex,
        "nonce-1",
        &node_pub,
        now_s,
        None,
        None,
        Some(HoldState::Clear),
        false,
    );
    assert_eq!(check.decision, AttestationDecision::Refused);
    assert!(!check.approved);
    assert_eq!(check.error_code.as_deref(), Some("build_not_pinned"));

    // 2. Pin build hash & verify atomic 0600 file
    let pin_receipt = pin_build(
        &store,
        Some("gateway"),
        &pcr0.to_uppercase(),
        Some("v1.0.0 reproducible"),
        None,
        None,
        "2026-12-30T12:00:00Z",
    )
    .unwrap();
    assert_eq!(pin_receipt.pinned_build.hash_alg, "sha384");
    assert_eq!(pin_receipt.pinned_build.build_hash, pcr0);
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(&pin_path).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }

    let pinned_policy = store.load().unwrap();
    let ok_check = verify_signed_nitro_document(
        &pinned_policy,
        Component::Gateway,
        &fresh_doc,
        &nitro_root_pub_hex,
        "nonce-1",
        &node_pub,
        now_s,
        None,
        None,
        Some(HoldState::Clear),
        false,
    );
    assert_eq!(ok_check.decision, AttestationDecision::Approved);
    assert!(ok_check.approved);

    // Fix 8: Overflow-safe timestamp skew check (i64::MIN / i64::MAX must NOT panic!)
    for (att_ts, cur_ts) in [
        (i64::MIN, i64::MAX),
        (i64::MAX, i64::MIN),
        (1, i64::MAX),
        (i64::MAX, 1),
    ] {
        let overflow_res = verify_enclave_attestation(
            &pinned_policy,
            &NitroAttestationInput {
                component: "gateway".into(),
                challenge_nonce: "n".into(),
                attested_nonce: "n".into(),
                attested_timestamp_s: att_ts,
                now_s: cur_ts,
                pcr0_hash: pcr0.clone(),
                attested_node_pubkey_hex: node_pub.clone(),
                target_node_pubkey_hex: node_pub.clone(),
                document_signature_valid: true,
                reviewer_pubkey_hex: None,
                reviewer_signature_hex: None,
                hold_state: Some(HoldState::Clear),
                switching_to_new_build: false,
            },
        );
        assert!(!overflow_res.approved);
        assert_eq!(
            overflow_res.error_code.as_deref(),
            Some("attestation_stale")
        );
    }

    // 3. Reject tampered Nitro document signature, wrong nonce, stale, future, node key, PCR0
    let mut bad_sig_doc = fresh_doc.clone();
    bad_sig_doc.signature_b64 = B64.encode([0u8; 64]);
    assert_eq!(
        verify_signed_nitro_document(
            &pinned_policy,
            Component::Gateway,
            &bad_sig_doc,
            &nitro_root_pub_hex,
            "nonce-1",
            &node_pub,
            now_s,
            None,
            None,
            Some(HoldState::Clear),
            false,
        )
        .error_code
        .as_deref(),
        Some("attestation_signature_invalid")
    );
    assert_eq!(
        verify_signed_nitro_document(
            &pinned_policy,
            Component::Gateway,
            &fresh_doc,
            &nitro_root_pub_hex,
            "different-challenge-nonce",
            &node_pub,
            now_s,
            None,
            None,
            Some(HoldState::Clear),
            false,
        )
        .error_code
        .as_deref(),
        Some("nonce_mismatch")
    );
    let stale_doc = make_doc(&pcr0, "nonce-stale", now_s - 301, &node_pub);
    assert_eq!(
        verify_signed_nitro_document(
            &pinned_policy,
            Component::Gateway,
            &stale_doc,
            &nitro_root_pub_hex,
            "nonce-stale",
            &node_pub,
            now_s,
            None,
            None,
            Some(HoldState::Clear),
            false,
        )
        .error_code
        .as_deref(),
        Some("attestation_stale")
    );
    let future_doc = make_doc(&pcr0, "nonce-future", now_s + 301, &node_pub);
    assert_eq!(
        verify_signed_nitro_document(
            &pinned_policy,
            Component::Gateway,
            &future_doc,
            &nitro_root_pub_hex,
            "nonce-future",
            &node_pub,
            now_s,
            None,
            None,
            Some(HoldState::Clear),
            false,
        )
        .error_code
        .as_deref(),
        Some("attestation_stale")
    );
    assert_eq!(
        verify_signed_nitro_document(
            &pinned_policy,
            Component::Gateway,
            &fresh_doc,
            &nitro_root_pub_hex,
            "nonce-1",
            &evil_node_pub,
            now_s,
            None,
            None,
            Some(HoldState::Clear),
            false,
        )
        .error_code
        .as_deref(),
        Some("node_pubkey_mismatch")
    );
    let bad_pcr_doc = make_doc(&wrong_pcr0, "nonce-pcr", now_s - 5, &node_pub);
    assert_eq!(
        verify_signed_nitro_document(
            &pinned_policy,
            Component::Gateway,
            &bad_pcr_doc,
            &nitro_root_pub_hex,
            "nonce-pcr",
            &node_pub,
            now_s,
            None,
            None,
            Some(HoldState::Clear),
            false,
        )
        .error_code
        .as_deref(),
        Some("build_hash_mismatch")
    );

    // 4. Team reviewer policy (`require-attestation <key>`) & +48h HOLD gate
    let (reviewer_pk_hex, valid_rev_sig) =
        sign_build_review_hex(&reviewer_seed, Component::Gateway, &pcr0).unwrap();
    let req_rcpt = require_attestation(&store, &reviewer_pk_hex, "2026-12-30T12:01:00Z").unwrap();
    assert!(req_rcpt.added);
    let team_policy = store.load().unwrap();

    assert_eq!(
        verify_signed_nitro_document(
            &team_policy,
            Component::Gateway,
            &fresh_doc,
            &nitro_root_pub_hex,
            "nonce-1",
            &node_pub,
            now_s,
            None,
            None,
            Some(HoldState::Clear),
            false,
        )
        .error_code
        .as_deref(),
        Some("reviewer_attestation_missing")
    );
    assert_eq!(
        verify_signed_nitro_document(
            &team_policy,
            Component::Gateway,
            &fresh_doc,
            &nitro_root_pub_hex,
            "nonce-1",
            &node_pub,
            now_s,
            Some(&reviewer_pk_hex),
            Some(&"0".repeat(128)),
            Some(HoldState::Clear),
            false,
        )
        .error_code
        .as_deref(),
        Some("reviewer_attestation_invalid")
    );
    assert!(
        verify_signed_nitro_document(
            &team_policy,
            Component::Gateway,
            &fresh_doc,
            &nitro_root_pub_hex,
            "nonce-1",
            &node_pub,
            now_s,
            Some(&reviewer_pk_hex),
            Some(&valid_rev_sig),
            Some(HoldState::Clear),
            false,
        )
        .approved
    );
    for hold in [HoldState::ActiveHold, HoldState::MissingLog] {
        let res = verify_signed_nitro_document(
            &team_policy,
            Component::Gateway,
            &fresh_doc,
            &nitro_root_pub_hex,
            "nonce-1",
            &node_pub,
            now_s,
            Some(&reviewer_pk_hex),
            Some(&valid_rev_sig),
            Some(hold),
            true,
        );
        assert_eq!(
            res.error_code.as_deref(),
            Some("active_hold_or_missing_log")
        );
    }

    // 5. Fix 2: Real cryptographic CLI `verify-attestation` (NO self-reported booleans!)
    let bin_home = TempDir::new().unwrap();
    let (c, out, e) = run_bin(
        &["pin-build", &pcr0, "--component", "gateway", "--json"],
        None,
        &[("PDD_KEY_HELPER_HOME", bin_home.path().to_str().unwrap())],
    );
    assert_eq!(c, 0, "stderr={e}");
    let pv: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(pv["pinned_build"]["build_hash"], pcr0);

    let signed_doc_json = serde_json::to_string(&fresh_doc).unwrap();
    let (c, out, e) = run_bin(
        &[
            "verify-attestation",
            "--root-pubkey-hex",
            &nitro_root_pub_hex,
            "--challenge-nonce",
            "nonce-1",
            "--target-node-pubkey-hex",
            &node_pub,
            "--component",
            "gateway",
            "--json",
        ],
        Some(&signed_doc_json),
        &[("PDD_KEY_HELPER_HOME", bin_home.path().to_str().unwrap())],
    );
    assert_eq!(c, 0, "stderr={e}");
    let av: Value = serde_json::from_str(&out).unwrap();
    assert_eq!(av["approved"], true);

    // Forged COSE_Sign1 signature MUST fail through the real CLI binary!
    let forged_doc_json = serde_json::to_string(&bad_sig_doc).unwrap();
    let (c, _, e) = run_bin(
        &[
            "verify-attestation",
            "--root-pubkey-hex",
            &nitro_root_pub_hex,
            "--challenge-nonce",
            "nonce-1",
            "--target-node-pubkey-hex",
            &node_pub,
            "--component",
            "gateway",
            "--json",
        ],
        Some(&forged_doc_json),
        &[("PDD_KEY_HELPER_HOME", bin_home.path().to_str().unwrap())],
    );
    assert_eq!(c, 1);
    assert!(e.contains("attestation_signature_invalid"), "stderr={e}");

    // Self-reported boolean JSON payload MUST be rejected with exit 2!
    let fake_bool_json = r#"{"document_signature_valid":true,"pcr0_hash":"aaa"}"#;
    let (c, _, _) = run_bin(
        &[
            "verify-attestation",
            "--root-pubkey-hex",
            &nitro_root_pub_hex,
            "--challenge-nonce",
            "nonce-1",
            "--target-node-pubkey-hex",
            &node_pub,
            "--json",
        ],
        Some(fake_bool_json),
        &[("PDD_KEY_HELPER_HOME", bin_home.path().to_str().unwrap())],
    );
    assert_eq!(c, 2);
}

// ============================================================================
// G3.7 — Code-Bound Property & Fuzz Suite (250+ deterministic worlds)
// ============================================================================

struct Lcg(u64);
impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0
    }
    fn next_usize(&mut self, max: usize) -> usize {
        (self.next() as usize) % max
    }
}

#[test]
fn g3_formal_property_fuzz_250_worlds() {
    let mut rng = Lcg(0x5044_445f_4733_5f31);
    let sender = DeviceIdentity::generate("fuzz-s", "S", Platform::Macos).unwrap();
    let recipient = DeviceIdentity::generate("fuzz-r", "R", Platform::Linux).unwrap();
    let sender_pub = sender.public_enrollment();
    let recipient_pub = recipient.public_enrollment();

    let sender_store = LocalKeyStore::Ephemeral(EphemeralTestBackend::new(Platform::Macos));
    sender_store
        .store_secret(
            "acc-fuzz",
            "codex",
            Zeroizing::new("SYNTH_FUZZ_SECRET_0001".into()),
        )
        .unwrap();
    let sealed = seal_account_for_pairing(
        &sender_store,
        &SealAccountRequest {
            sender: &sender,
            recipient_public: &recipient_pub,
            session_id: "sess-fuzz",
            account_id: "acc-fuzz",
            provider: "codex",
            label: "fuzz",
            payer_kind: PayerKind::PersonalSubscription,
            ttl_seconds: 300,
            now_s: 1_798_632_000,
        },
    )
    .unwrap();
    let recv_store = EphemeralTestBackend::new(Platform::Linux);
    let mut guard = PairingReplayGuard::new();

    for i in 0..250 {
        let mut env = sealed.envelope.clone();
        let bit = 1u8 << (rng.next() % 8);
        match i % 5 {
            0 => {
                let mut bytes = B64.decode(&env.ciphertext_b64).unwrap();
                let idx = rng.next_usize(bytes.len());
                bytes[idx] ^= bit;
                env.ciphertext_b64 = B64.encode(bytes);
            }
            1 => {
                let mut bytes = B64.decode(&env.nonce_b64).unwrap();
                let idx = rng.next_usize(bytes.len());
                bytes[idx] ^= bit;
                env.nonce_b64 = B64.encode(bytes);
            }
            2 => {
                let mut bytes = B64.decode(&env.ephemeral_pubkey_b64).unwrap();
                let idx = rng.next_usize(bytes.len());
                bytes[idx] ^= bit;
                env.ephemeral_pubkey_b64 = B64.encode(bytes);
            }
            3 => {
                let mut bytes = B64.decode(&env.sender_signature_b64).unwrap();
                let idx = rng.next_usize(bytes.len());
                bytes[idx] ^= bit;
                env.sender_signature_b64 = B64.encode(bytes);
            }
            _ => {
                let mut bytes = hex::decode(&env.aad_hash_hex).unwrap();
                let idx = rng.next_usize(bytes.len());
                bytes[idx] ^= bit;
                env.aad_hash_hex = hex::encode(bytes);
            }
        }
        let res = open_and_store_pairing_envelope(
            &recv_store,
            &recipient,
            &sender_pub,
            &env,
            Some(&sealed.sas_code),
            1_798_632_010,
            &mut guard,
        );
        assert!(
            res.is_err(),
            "fuzz iter {i}: single-bit tamper MUST be rejected"
        );
    }

    let payers = [
        PayerKind::PersonalSubscription,
        PayerKind::PaidApi,
        PayerKind::OrgSeat,
    ];
    let env_map = BTreeMap::from([("PDD_TELEMETRY".to_string(), "0".to_string())]);
    let tel = OfflineTelemetryGuard::new();
    for i in 0..250 {
        let origin_payer = payers[rng.next_usize(payers.len())];
        let mut seats = vec![LocalSeatQuota {
            account_id: "origin".into(),
            provider: Provider::Codex,
            label: "origin".into(),
            payer_kind: origin_payer,
            status: SeatStatus::Cooling,
            five_hour_used_percent: 100.0,
            weekly_used_percent: 90.0,
            five_hour_reset_at: Some("2026-12-30T15:00:00Z".into()),
            weekly_reset_at: None,
            awake_reset_pending: true,
            pinned: false,
            auto_switch_enabled: true,
            stored_locally_only: true,
        }];
        let n = 1 + rng.next_usize(6);
        for j in 0..n {
            seats.push(LocalSeatQuota {
                account_id: format!("cand-{j}"),
                provider: Provider::Codex,
                label: format!("cand-{j}"),
                payer_kind: payers[rng.next_usize(payers.len())],
                status: if rng.next().is_multiple_of(3) {
                    SeatStatus::Cooling
                } else {
                    SeatStatus::Ready
                },
                five_hour_used_percent: (rng.next() % 100) as f64,
                weekly_used_percent: (rng.next() % 100) as f64,
                five_hour_reset_at: None,
                weekly_reset_at: None,
                awake_reset_pending: false,
                pinned: false,
                auto_switch_enabled: true,
                stored_locally_only: true,
            });
        }
        let req = SelectSeatRequest {
            provider: Provider::Codex,
            current_account_id: Some("origin".into()),
            pin_label: None,
            override_label: None,
            allow_payer_switch: false,
        };
        match select_local_seat(&mut seats, &req, &env_map, &tel) {
            Ok(sel) => {
                assert_eq!(
                    sel.payer_kind, origin_payer,
                    "fuzz iter {i}: silent payer switch violated!"
                );
                assert_eq!(sel.mode, SelectionMode::AutoSwitched);
            }
            Err(OfflineError::PayerSwitchRefused { from, to, .. }) => {
                assert_eq!(from, origin_payer);
                assert_ne!(to, origin_payer);
            }
            Err(OfflineError::AllCooling(_)) => {}
            Err(other) => panic!("unexpected offline error: {other}"),
        }
        assert_eq!(tel.calls(), 0);
    }

    let pinned_hash = "d".repeat(96);
    let mut policy = BuildPinPolicy::default();
    let _ = build_quota_table(&[], None, "2026-12-30T12:00:00Z".into(), &env_map, &tel);
    let _ = resolve_backend(Platform::Linux, false, None, None).unwrap();
    let _ = run_cli(
        &["--version".into()],
        None,
        &env_map,
        Some(Platform::Linux),
        None,
    );

    for i in 0..250 {
        let is_pinned = (i % 4) != 0;
        policy.pinned_builds.clear();
        if is_pinned {
            policy.pinned_builds.insert(
                "gateway".into(),
                pdd_key_helper::pinning::PinnedBuild {
                    build_hash: pinned_hash.clone(),
                    hash_alg: "sha384".into(),
                    pinned_at: "2026-12-30T12:00:00Z".into(),
                    note: None,
                },
            );
        }
        let doc_sig = !rng.next().is_multiple_of(5);
        let same_nonce = !rng.next().is_multiple_of(5);
        let skew: i64 = ((rng.next() % 700) as i64) - 350;
        let same_node = !rng.next().is_multiple_of(5);
        let same_pcr0 = !rng.next().is_multiple_of(3);
        let hold = match rng.next() % 4 {
            0 => HoldState::ActiveHold,
            1 => HoldState::MissingLog,
            _ => HoldState::Clear,
        };
        let input = NitroAttestationInput {
            component: "gateway".into(),
            challenge_nonce: "c-nonce".into(),
            attested_nonce: if same_nonce { "c-nonce" } else { "x-nonce" }.into(),
            attested_timestamp_s: 1_798_632_000 + skew,
            now_s: 1_798_632_000,
            pcr0_hash: if same_pcr0 {
                pinned_hash.clone()
            } else {
                "e".repeat(96)
            },
            attested_node_pubkey_hex: "1".repeat(64),
            target_node_pubkey_hex: if same_node {
                "1".repeat(64)
            } else {
                "2".repeat(64)
            },
            document_signature_valid: doc_sig,
            reviewer_pubkey_hex: None,
            reviewer_signature_hex: None,
            hold_state: Some(hold),
            switching_to_new_build: false,
        };
        let verdict = verify_enclave_attestation(&policy, &input);
        let should_approve = is_pinned
            && doc_sig
            && same_nonce
            && skew.abs() <= 300
            && same_node
            && same_pcr0
            && hold == HoldState::Clear;
        assert_eq!(
            verdict.approved, should_approve,
            "fuzz iter {i}: pinning verdict mismatch (verdict={verdict:?})"
        );
    }
    assert_eq!(
        PairingError::PairingMitmRejected(String::new()).code(),
        "pairing_mitm_rejected"
    );
}
