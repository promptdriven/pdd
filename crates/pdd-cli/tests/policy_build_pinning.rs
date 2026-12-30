//! Real `pdd` binary integration test verifying production CLI routing of
//! `pdd policy pin-build <HASH>` and `pdd policy require-attestation <KEY>`.

use serde_json::Value;
use std::process::Command;
use tempfile::TempDir;

fn pdd_bin() -> &'static str {
    env!("CARGO_BIN_EXE_pdd")
}

#[test]
fn pdd_policy_pin_build_and_require_attestation_route_end_to_end() {
    let tmp = TempDir::new().unwrap();
    let home = tmp.path().to_str().unwrap();
    let build_hash = "a".repeat(96);
    let reviewer_key = "1".repeat(64);

    // 1. Pin gateway build via real `pdd` CLI binary
    let out = Command::new(pdd_bin())
        .args([
            "policy",
            "pin-build",
            &build_hash,
            "--component",
            "gateway",
            "--note",
            "v1.0.0",
            "--json",
        ])
        .env("PDD_KEY_HELPER_HOME", home)
        .env("PDD_TELEMETRY", "0")
        .output()
        .expect("run pdd policy pin-build");
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).expect("json stdout");
    assert_eq!(parsed["component"], "gateway");
    assert_eq!(parsed["pinned_build"]["build_hash"], build_hash);
    assert_eq!(parsed["pinned_build"]["hash_alg"], "sha384");

    // 2. Register team reviewer key via real `pdd policy require-attestation`
    let out = Command::new(pdd_bin())
        .args(["policy", "require-attestation", &reviewer_key, "--json"])
        .env("PDD_KEY_HELPER_HOME", home)
        .env("PDD_TELEMETRY", "0")
        .output()
        .expect("run pdd policy require-attestation");
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let parsed: Value = serde_json::from_slice(&out.stdout).expect("json stdout");
    assert_eq!(parsed["added"], true);
    assert_eq!(parsed["reviewer_pubkey_hex"], reviewer_key);

    // 3. Subsequent pin-build without reviewer signature fails closed through real `pdd` CLI!
    let next_hash = "b".repeat(96);
    let out = Command::new(pdd_bin())
        .args(["policy", "pin-build", &next_hash, "--component", "gateway"])
        .env("PDD_KEY_HELPER_HOME", home)
        .env("PDD_TELEMETRY", "0")
        .output()
        .expect("run pdd policy pin-build missing reviewer sig");
    assert_eq!(out.status.code(), Some(1));
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        combined.contains("reviewer_attestation_missing"),
        "expected reviewer_attestation_missing, got: {combined}"
    );
}
