// Prompt: prompts/cli/build-pinning.prompt.md

//! Key Helper personal Build Pinning policy surface wired under `pdd-accounts::cli::policy`:
//! - `pdd policy pin-build <hash> [--component gateway|key_helper] [--note TEXT] [--reviewer-key HEX] [--reviewer-sig HEX] [--json]`
//! - `pdd policy require-attestation <reviewer_pubkey_hex> [--json]`

use chrono::Utc;
use pdd_key_helper::pinning::{pin_build, require_attestation, BuildPinStore};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PolicyCommandOutput {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

/// Executes `pdd policy pin-build <build_hash>` against the local atomic `0600` policy store.
pub fn run_policy_pin_build(
    build_hash: &str,
    component: Option<&str>,
    note: Option<&str>,
    reviewer_pubkey_hex: Option<&str>,
    reviewer_signature_hex: Option<&str>,
    json_output: bool,
    env: &BTreeMap<String, String>,
) -> PolicyCommandOutput {
    let store = BuildPinStore::from_env(env);
    let now_iso = Utc::now().to_rfc3339_opts(chrono::SecondsFormat::Secs, true);
    match pin_build(
        &store,
        component,
        build_hash,
        note,
        reviewer_pubkey_hex,
        reviewer_signature_hex,
        &now_iso,
    ) {
        Ok(receipt) => {
            let stdout = if json_output {
                format!("{}\n", serde_json::to_string_pretty(&receipt).unwrap())
            } else {
                format!(
                    "Pinned {} build {} ({})\n",
                    receipt.component,
                    receipt.pinned_build.build_hash,
                    receipt.pinned_build.hash_alg
                )
            };
            PolicyCommandOutput {
                exit_code: 0,
                stdout,
                stderr: String::new(),
            }
        }
        Err(err) => {
            let exit_code = match err.code() {
                "invalid_component" | "invalid_build_hash" => 2,
                _ => 1,
            };
            PolicyCommandOutput {
                exit_code,
                stdout: String::new(),
                stderr: format!("{err}\n"),
            }
        }
    }
}

/// Executes `pdd policy require-attestation <reviewer_pubkey_hex>` against the local policy store.
pub fn run_policy_require_attestation(
    reviewer_pubkey_hex: &str,
    json_output: bool,
    env: &BTreeMap<String, String>,
) -> PolicyCommandOutput {
    let store = BuildPinStore::from_env(env);
    let now_iso = Utc::now().to_rfc3339_opts(chrono::SecondsFormat::Secs, true);
    match require_attestation(&store, reviewer_pubkey_hex, &now_iso) {
        Ok(receipt) => {
            let stdout = if json_output {
                format!("{}\n", serde_json::to_string_pretty(&receipt).unwrap())
            } else {
                format!(
                    "Required team attestation reviewer key {} (total: {})\n",
                    receipt.reviewer_pubkey_hex,
                    receipt.required_reviewer_pubkeys.len()
                )
            };
            PolicyCommandOutput {
                exit_code: 0,
                stdout,
                stderr: String::new(),
            }
        }
        Err(err) => PolicyCommandOutput {
            exit_code: 2,
            stdout: String::new(),
            stderr: format!("{err}\n"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pdd_key_helper::pinning::{sign_build_review_hex, Component};
    use tempfile::TempDir;

    #[test]
    fn policy_pin_build_and_require_attestation_work_locally() {
        let tmp = TempDir::new().unwrap();
        let env = BTreeMap::from([(
            "PDD_KEY_HELPER_HOME".to_string(),
            tmp.path().to_string_lossy().into_owned(),
        )]);
        let reviewer_seed = [0x33u8; 32];
        let hash = "f".repeat(96);
        let (reviewer_pk, reviewer_sig) =
            sign_build_review_hex(&reviewer_seed, Component::Gateway, &hash).unwrap();

        let req_out = run_policy_require_attestation(&reviewer_pk, true, &env);
        assert_eq!(req_out.exit_code, 0, "stderr={}", req_out.stderr);
        assert!(req_out.stdout.contains(&reviewer_pk));

        // Pinning without reviewer signature fails closed!
        let missing_sig =
            run_policy_pin_build(&hash, Some("gateway"), None, None, None, true, &env);
        assert_eq!(missing_sig.exit_code, 1);
        assert!(missing_sig.stderr.contains("reviewer_attestation_missing"));

        // Pinning with valid reviewer signature succeeds!
        let ok_pin = run_policy_pin_build(
            &hash,
            Some("gateway"),
            Some("team-approved"),
            Some(&reviewer_pk),
            Some(&reviewer_sig),
            true,
            &env,
        );
        assert_eq!(ok_pin.exit_code, 0, "stderr={}", ok_pin.stderr);
        assert!(ok_pin.stdout.contains(&hash));

        // Verify real production dispatch through `run_accounts_cli` (zero dead code).
        let cli_tmp = TempDir::new().unwrap();
        let cli_env = BTreeMap::from([(
            "PDD_KEY_HELPER_HOME".to_string(),
            cli_tmp.path().to_string_lossy().into_owned(),
        )]);
        let mut req_opts = BTreeMap::new();
        req_opts.insert(
            "--json".to_string(),
            crate::cli::AccountsOptionValue::Flag(true),
        );
        let req_res = crate::cli::run_accounts_cli(&crate::cli::AccountsCliInput {
            command_id: "policy.require-attestation",
            operands: std::slice::from_ref(&reviewer_pk),
            options: &req_opts,
            cwd: cli_tmp.path(),
            env: &cli_env,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stdin_text: None,
        });
        assert_eq!(req_res.exit_code(), 0, "msg={}", req_res.message());
        assert!(req_res.message().contains(&reviewer_pk));

        let mut pin_opts = BTreeMap::new();
        pin_opts.insert(
            "--component".to_string(),
            crate::cli::AccountsOptionValue::Text("gateway".to_string()),
        );
        pin_opts.insert(
            "--reviewer-key".to_string(),
            crate::cli::AccountsOptionValue::Text(reviewer_pk.clone()),
        );
        pin_opts.insert(
            "--reviewer-sig".to_string(),
            crate::cli::AccountsOptionValue::Text(reviewer_sig.clone()),
        );
        pin_opts.insert(
            "--json".to_string(),
            crate::cli::AccountsOptionValue::Flag(true),
        );
        let pin_res = crate::cli::run_accounts_cli(&crate::cli::AccountsCliInput {
            command_id: "policy.pin-build",
            operands: std::slice::from_ref(&hash),
            options: &pin_opts,
            cwd: cli_tmp.path(),
            env: &cli_env,
            stdin_is_tty: false,
            stdout_is_tty: false,
            stdin_text: None,
        });
        assert_eq!(pin_res.exit_code(), 0, "msg={}", pin_res.message());
        assert!(pin_res.message().contains(&hash));
    }
}
