// Prompt: prompts/cli/login-pool.prompt.md

//! Fail-closed client-side hybrid encryption (`RSAES_OAEP_SHA_256` + `AES-256-GCM`)
//! for `POST /v1/accounts` and `POST /v1/accounts/{account_id}/credentials` uploads
//! using the PDD Cloud RSA-4096 upload public key.

use crate::cloud::client::{
    cloud_accounts_request_with_status, resolve_cloud_accounts_endpoint, CloudRequestOptions,
};
use crate::core::types::CloudAccountsError;
use base64::engine::general_purpose::STANDARD as BASE64_STANDARD;
use base64::Engine as _;
use rand_core::OsRng;
use ring::aead::{Aad, LessSafeKey, Nonce, UnboundKey, AES_256_GCM};
use ring::rand::{SecureRandom, SystemRandom};
use rsa::pkcs8::{DecodePublicKey, EncodePublicKey};
use rsa::traits::PublicKeyParts;
use rsa::{Oaep, RsaPublicKey};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::Path;
use url::Url;
use zeroize::{Zeroize, Zeroizing};

pub const UPLOAD_ENVELOPE_SCHEMA: i64 = 1;
pub const UPLOAD_KEY_ALGORITHM: &str = "RSAES_OAEP_SHA_256";
pub const UPLOAD_DATA_CIPHER: &str = "AES-256-GCM";
pub const UPLOAD_RSA_KEY_BITS: usize = 4096;
pub const UPLOAD_RSA_KEY_BYTES: usize = UPLOAD_RSA_KEY_BITS / 8;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UploadPublicKeyInfo {
    pub key_id: String,
    pub key_fingerprint_sha256: String,
    pub algorithm: String,
    pub cipher: String,
    pub public_key_pem: String,
    pub owner_github_id: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UploadPublicKeyResolution {
    Encrypted(UploadPublicKeyInfo),
    PlaintextLoopback,
}

/// Returns `true` for any non-loopback or unparseable Cloud Accounts origin.
///
/// Loopback origins (`localhost`, `127.0.0.1`, `::1`, `[::1]`) are non-production;
/// every other origin is treated as production and is unconditionally fail-closed
/// with zero plaintext override flag or environment variable.
pub fn is_production_cloud_origin(endpoint: &str) -> bool {
    let Ok(parsed) = Url::parse(endpoint.trim()) else {
        return true;
    };
    let Some(host) = parsed.host_str() else {
        return true;
    };
    let lower = host.to_ascii_lowercase();
    !matches!(lower.as_str(), "localhost" | "127.0.0.1" | "::1" | "[::1]")
}

fn is_valid_sha256_hex(value: &str) -> bool {
    value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit())
}

fn parse_and_verify_upload_rsa_4096_key(
    public_key_pem: &str,
    expected_fingerprint_sha256: &str,
) -> Result<(RsaPublicKey, String), CloudAccountsError> {
    let expected_fp = expected_fingerprint_sha256.trim().to_ascii_lowercase();
    if !is_valid_sha256_hex(&expected_fp) {
        return Err(CloudAccountsError::new(
            "PDD Cloud upload public key fingerprint is missing or malformed (expected 64 hex chars).",
            "upload_key_invalid",
        )
        .with_exit_code(1));
    }

    let pub_key = RsaPublicKey::from_public_key_pem(public_key_pem).map_err(|e| {
        CloudAccountsError::new(
            format!("Invalid PDD Cloud upload public key PEM: {e}"),
            "upload_key_invalid",
        )
        .with_exit_code(1)
    })?;

    let modulus_bytes = pub_key.size();
    let modulus_bits = pub_key.n().bits();
    if modulus_bytes != UPLOAD_RSA_KEY_BYTES || modulus_bits != UPLOAD_RSA_KEY_BITS {
        return Err(CloudAccountsError::new(
            format!(
                "Refusing PDD Cloud upload public key with RSA modulus size {modulus_bits} bits (expected {UPLOAD_RSA_KEY_BITS} bits)."
            ),
            "upload_key_invalid",
        )
        .with_exit_code(1));
    }

    let der = pub_key.to_public_key_der().map_err(|e| {
        CloudAccountsError::new(
            format!("Failed encoding PDD Cloud upload public key DER: {e}"),
            "upload_key_invalid",
        )
        .with_exit_code(1)
    })?;
    let computed_fp = hex::encode(Sha256::digest(der.as_bytes()));
    if computed_fp != expected_fp {
        return Err(CloudAccountsError::new(
            "PDD Cloud upload public key fingerprint mismatch.",
            "upload_key_invalid",
        )
        .with_exit_code(1));
    }

    Ok((pub_key, computed_fp))
}

/// Fetch and validate the PDD Cloud RSA-4096 upload public key.
///
/// Fail-closed rules:
/// - Production / non-loopback origin: unconditionally refuses plaintext (`upload_encryption_required`,
///   exit `1`), even if the server responds `{"enabled": false}`.
/// - Loopback origin: permits plaintext ONLY when `GET /v1/accounts/upload-public-key` returns
///   HTTP `200` with explicit `{"enabled": false}`.
/// - Any HTTP error (`401`/`403`/`404`/`5xx`), timeout, network error, malformed JSON, or invalid
///   key metadata fails closed with exit `1`.
pub fn fetch_upload_public_key(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Result<UploadPublicKeyResolution, CloudAccountsError> {
    let endpoint = resolve_cloud_accounts_endpoint(env)?;
    let is_prod = is_production_cloud_origin(&endpoint);

    let (status, resp) = cloud_accounts_request_with_status(
        "GET",
        "/v1/accounts/upload-public-key",
        &CloudRequestOptions {
            body: None,
            cwd,
            env,
            timeout_ms: 8_000,
            max_retries: Some(0),
            deadline_ms: None,
        },
    )
    .map_err(|err| {
        if err.code() == "missing_auth_token" {
            return err;
        }
        CloudAccountsError::new(
            format!(
                "Refusing credential upload because the PDD Cloud upload public key could not be verified: {}",
                err.message()
            ),
            "upload_encryption_required",
        )
        .with_status(err.status())
        .with_exit_code(1)
    })?;

    if status != 200 {
        return Err(CloudAccountsError::new(
            format!(
                "Refusing credential upload because GET /v1/accounts/upload-public-key returned HTTP {status}."
            ),
            "upload_encryption_required",
        )
        .with_status(status)
        .with_exit_code(1));
    }

    let enabled = resp.get("enabled").and_then(Value::as_bool).ok_or_else(|| {
        CloudAccountsError::new(
            "PDD Cloud returned a malformed upload public key response (missing boolean enabled field).",
            "upload_key_invalid",
        )
        .with_exit_code(1)
    })?;

    if !enabled {
        if is_prod {
            return Err(CloudAccountsError::new(
                "Refusing unencrypted credential upload to PDD Cloud: upload encryption is required on non-loopback origins.",
                "upload_encryption_required",
            )
            .with_exit_code(1));
        }
        return Ok(UploadPublicKeyResolution::PlaintextLoopback);
    }

    let key_id = resp
        .get("key_id")
        .and_then(Value::as_str)
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            CloudAccountsError::new(
                "PDD Cloud upload public key response is missing key_id.",
                "upload_key_invalid",
            )
            .with_exit_code(1)
        })?
        .to_string();

    let public_key_pem = resp
        .get("public_key_pem")
        .and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty())
        .ok_or_else(|| {
            CloudAccountsError::new(
                "PDD Cloud upload public key response is missing public_key_pem.",
                "upload_key_invalid",
            )
            .with_exit_code(1)
        })?
        .to_string();

    let algorithm = resp
        .get("algorithm")
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if algorithm != UPLOAD_KEY_ALGORITHM {
        return Err(CloudAccountsError::new(
            format!(
                "Unsupported PDD Cloud upload key algorithm \"{algorithm}\" (expected {UPLOAD_KEY_ALGORITHM})."
            ),
            "upload_key_invalid",
        )
        .with_exit_code(1));
    }

    let cipher = resp
        .get("cipher")
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if cipher != UPLOAD_DATA_CIPHER {
        return Err(CloudAccountsError::new(
            format!(
                "Unsupported PDD Cloud upload cipher \"{cipher}\" (expected {UPLOAD_DATA_CIPHER})."
            ),
            "upload_key_invalid",
        )
        .with_exit_code(1));
    }

    let owner_github_id = resp
        .get("owner_github_id")
        .and_then(Value::as_i64)
        .filter(|&id| id > 0)
        .ok_or_else(|| {
            CloudAccountsError::new(
                "PDD Cloud upload public key response is missing a valid positive owner_github_id.",
                "upload_key_invalid",
            )
            .with_exit_code(1)
        })?;

    let raw_fp = resp
        .get("key_fingerprint_sha256")
        .and_then(Value::as_str)
        .unwrap_or("");
    let (_pub_key, verified_fp) = parse_and_verify_upload_rsa_4096_key(&public_key_pem, raw_fp)?;

    Ok(UploadPublicKeyResolution::Encrypted(UploadPublicKeyInfo {
        key_id,
        key_fingerprint_sha256: verified_fp,
        algorithm: algorithm.to_string(),
        cipher: cipher.to_string(),
        public_key_pem,
        owner_github_id,
    }))
}

/// Build the exact canonical JSON AAD for schema 1 encrypted credential uploads.
///
/// Keys are alphabetically ordered with compact separators (`","` and `":"`):
/// `{"key_fingerprint_sha256":"<lower64>","owner_github_id":123,"provider":"codex","schema":1}`
pub fn build_upload_aad(
    provider: &str,
    owner_github_id: i64,
    key_fingerprint_sha256: &str,
) -> Vec<u8> {
    let mut map = BTreeMap::new();
    map.insert(
        "key_fingerprint_sha256",
        Value::String(key_fingerprint_sha256.trim().to_ascii_lowercase()),
    );
    map.insert("owner_github_id", Value::from(owner_github_id));
    map.insert(
        "provider",
        Value::String(provider.trim().to_ascii_lowercase()),
    );
    map.insert("schema", Value::from(UPLOAD_ENVELOPE_SCHEMA));
    serde_json::to_vec(&map).expect("canonical upload AAD serialization")
}

/// Encrypt a credential bundle on the client using the verified RSA-4096 upload public key.
///
/// Generates a fresh 32-byte `AES-256-GCM` DEK and 12-byte nonce via `ring::rand::SystemRandom`,
/// binds canonical AAD `{key_fingerprint_sha256, owner_github_id, provider, schema: 1}`, wraps
/// the DEK with `RSAES_OAEP_SHA_256`, and zeroizes sensitive buffers in RAM on every path.
pub fn encrypt_upload_bundle_with_public_key_pem(
    bundle: &Value,
    public_key_pem: &str,
    key_id: &str,
    expected_fingerprint_sha256: &str,
    provider: &str,
    owner_github_id: i64,
) -> Result<Value, CloudAccountsError> {
    let trimmed_key_id = key_id.trim();
    if trimmed_key_id.is_empty() {
        return Err(CloudAccountsError::new(
            "PDD Cloud upload public key_id must not be empty.",
            "upload_key_invalid",
        )
        .with_exit_code(1));
    }
    if owner_github_id <= 0 {
        return Err(CloudAccountsError::new(
            "PDD Cloud upload owner_github_id must be positive.",
            "upload_key_invalid",
        )
        .with_exit_code(1));
    }
    if provider.trim().is_empty() {
        return Err(CloudAccountsError::new(
            "Provider name must not be empty for upload encryption.",
            "upload_encryption_failed",
        )
        .with_exit_code(1));
    }

    let (pub_key, computed_fp) =
        parse_and_verify_upload_rsa_4096_key(public_key_pem, expected_fingerprint_sha256)?;

    let mut plaintext = Zeroizing::new(serde_json::to_vec(bundle).map_err(|e| {
        CloudAccountsError::new(
            format!("Failed serializing credential bundle: {e}"),
            "upload_encryption_failed",
        )
        .with_exit_code(1)
    })?);
    if plaintext.is_empty() || plaintext.len() > 256 * 1024 {
        return Err(CloudAccountsError::new(
            "Credential bundle size is invalid for encrypted upload.",
            "upload_encryption_failed",
        )
        .with_exit_code(1));
    }

    let rng = SystemRandom::new();
    let mut upload_dek = Zeroizing::new([0u8; 32]);
    let mut nonce_bytes = Zeroizing::new([0u8; 12]);
    rng.fill(&mut *upload_dek).map_err(|_| {
        CloudAccountsError::new(
            "CSPRNG failed generating upload DEK.",
            "upload_encryption_failed",
        )
        .with_exit_code(1)
    })?;
    rng.fill(&mut *nonce_bytes).map_err(|_| {
        CloudAccountsError::new(
            "CSPRNG failed generating upload nonce.",
            "upload_encryption_failed",
        )
        .with_exit_code(1)
    })?;

    let aad = build_upload_aad(provider, owner_github_id, &computed_fp);
    let unbound = UnboundKey::new(&AES_256_GCM, &*upload_dek).map_err(|_| {
        CloudAccountsError::new(
            "Failed initializing AES-256-GCM key.",
            "upload_encryption_failed",
        )
        .with_exit_code(1)
    })?;
    let key = LessSafeKey::new(unbound);
    let nonce = Nonce::assume_unique_for_key(*nonce_bytes);
    key.seal_in_place_append_tag(nonce, Aad::from(&aad), &mut *plaintext)
        .map_err(|_| {
            CloudAccountsError::new("AES-256-GCM encryption failed.", "upload_encryption_failed")
                .with_exit_code(1)
        })?;

    let mut oaep_rng = OsRng;
    let wrapped_key = pub_key
        .encrypt(&mut oaep_rng, Oaep::new::<Sha256>(), &*upload_dek)
        .map_err(|e| {
            CloudAccountsError::new(
                format!("RSA-OAEP-SHA256 key wrap failed: {e}"),
                "upload_encryption_failed",
            )
            .with_exit_code(1)
        })?;

    let wrapped_b64 = BASE64_STANDARD.encode(&wrapped_key);
    let nonce_b64 = BASE64_STANDARD.encode(*nonce_bytes);
    let ciphertext_b64 = BASE64_STANDARD.encode(&*plaintext);

    // Explicitly zeroize sensitive buffers before returning (Zeroizing also scrubs on error paths).
    upload_dek.zeroize();
    nonce_bytes.zeroize();
    plaintext.zeroize();

    Ok(json!({
        "schema": UPLOAD_ENVELOPE_SCHEMA,
        "algorithm": UPLOAD_KEY_ALGORITHM,
        "cipher": UPLOAD_DATA_CIPHER,
        "key_id": trimmed_key_id,
        "key_fingerprint_sha256": computed_fp,
        "wrapped_key": wrapped_b64,
        "nonce": nonce_b64,
        "ciphertext": ciphertext_b64,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rsa::RsaPrivateKey;
    use std::sync::OnceLock;

    fn generate_test_rsa_key(bits: usize) -> RsaPrivateKey {
        use rsa::pkcs8::DecodePrivateKey;
        if let Ok(out) = std::process::Command::new("openssl")
            .args([
                "genpkey",
                "-algorithm",
                "RSA",
                "-pkeyopt",
                &format!("rsa_keygen_bits:{bits}"),
                "-outform",
                "DER",
            ])
            .output()
        {
            if out.status.success() {
                if let Ok(key) = RsaPrivateKey::from_pkcs8_der(&out.stdout) {
                    return key;
                }
            }
        }
        let mut rng = OsRng;
        RsaPrivateKey::new(&mut rng, bits).expect("rsa keygen")
    }

    fn test_rsa_4096_key() -> &'static (RsaPrivateKey, String, String) {
        static KEY: OnceLock<(RsaPrivateKey, String, String)> = OnceLock::new();
        KEY.get_or_init(|| {
            let priv_key = generate_test_rsa_key(4096);
            let pub_key = RsaPublicKey::from(&priv_key);
            let pub_pem = pub_key
                .to_public_key_pem(rsa::pkcs8::LineEnding::LF)
                .expect("pem");
            let pub_der = pub_key.to_public_key_der().expect("der");
            let fp = hex::encode(Sha256::digest(pub_der.as_bytes()));
            (priv_key, pub_pem, fp)
        })
    }

    #[test]
    fn production_origin_detection_is_strictly_loopback_vs_non_loopback() {
        assert!(!is_production_cloud_origin("http://127.0.0.1:8080"));
        assert!(!is_production_cloud_origin("https://localhost:8443"));
        assert!(!is_production_cloud_origin("http://[::1]:9000"));
        assert!(is_production_cloud_origin(
            "https://accounts.promptdriven.ai"
        ));
        assert!(is_production_cloud_origin("https://example.com"));
        assert!(is_production_cloud_origin("https://localhost.example.com"));
        assert!(is_production_cloud_origin("not-a-url"));
    }

    #[test]
    fn hybrid_encrypt_round_trips_with_rsa_4096_and_canonical_aad() {
        let (priv_key, pub_pem, fp) = test_rsa_4096_key();

        let bundle = json!({
            "auth_json": {
                "tokens": {
                    "access_token": "tok_rust_secret",
                    "refresh_token": "rt_rust_secret",
                    "id_token": "id_rust_secret",
                    "account_id": "acct_123"
                }
            }
        });

        let enc = encrypt_upload_bundle_with_public_key_pem(
            &bundle,
            pub_pem,
            "kms-key-fixture-1",
            fp,
            "codex",
            101,
        )
        .expect("encrypt");

        assert_eq!(enc["schema"], 1);
        assert_eq!(enc["algorithm"], UPLOAD_KEY_ALGORITHM);
        assert_eq!(enc["cipher"], UPLOAD_DATA_CIPHER);
        assert_eq!(enc["key_id"], "kms-key-fixture-1");
        assert_eq!(enc["key_fingerprint_sha256"], *fp);
        assert!(enc.get("aad").is_none());
        assert!(!enc.to_string().contains("rt_rust_secret"));

        // Unwrap RSA-4096 OAEP-SHA256 + AES-256-GCM to verify exact cryptographic format.
        let wrapped = BASE64_STANDARD
            .decode(enc["wrapped_key"].as_str().unwrap())
            .unwrap();
        assert_eq!(wrapped.len(), UPLOAD_RSA_KEY_BYTES);
        let dek = priv_key.decrypt(Oaep::new::<Sha256>(), &wrapped).unwrap();
        assert_eq!(dek.len(), 32);

        let nonce_raw = BASE64_STANDARD
            .decode(enc["nonce"].as_str().unwrap())
            .unwrap();
        assert_eq!(nonce_raw.len(), 12);
        let mut ct = BASE64_STANDARD
            .decode(enc["ciphertext"].as_str().unwrap())
            .unwrap();
        let aad = build_upload_aad("codex", 101, fp);
        assert_eq!(
            String::from_utf8(aad.clone()).unwrap(),
            format!(
                "{{\"key_fingerprint_sha256\":\"{fp}\",\"owner_github_id\":101,\"provider\":\"codex\",\"schema\":1}}"
            )
        );
        let key = LessSafeKey::new(UnboundKey::new(&AES_256_GCM, &dek).unwrap());
        let pt = key
            .open_in_place(
                Nonce::try_assume_unique_for_key(&nonce_raw).unwrap(),
                Aad::from(&aad),
                &mut ct,
            )
            .unwrap();
        let decoded: Value = serde_json::from_slice(pt).unwrap();
        assert_eq!(decoded, bundle);
    }

    #[test]
    fn rsa_2048_key_is_rejected_fail_closed() {
        let mut rng = OsRng;
        let weak_priv = RsaPrivateKey::new(&mut rng, 2048).expect("rsa-2048 keygen");
        let weak_pub = RsaPublicKey::from(&weak_priv);
        let weak_pem = weak_pub
            .to_public_key_pem(rsa::pkcs8::LineEnding::LF)
            .expect("pem");
        let weak_fp = hex::encode(Sha256::digest(
            weak_pub.to_public_key_der().expect("der").as_bytes(),
        ));

        let err = encrypt_upload_bundle_with_public_key_pem(
            &json!({"oauth_token": "tok"}),
            &weak_pem,
            "key-weak",
            &weak_fp,
            "claude",
            101,
        )
        .unwrap_err();
        assert_eq!(err.code(), "upload_key_invalid");
        assert!(err.message().contains("4096"));
    }

    #[test]
    fn fingerprint_mismatch_and_empty_fingerprint_are_rejected() {
        let (_priv_key, pub_pem, _fp) = test_rsa_4096_key();
        let mismatch = encrypt_upload_bundle_with_public_key_pem(
            &json!({"oauth_token": "tok"}),
            pub_pem,
            "key-1",
            "0000000000000000000000000000000000000000000000000000000000000000",
            "claude",
            101,
        )
        .unwrap_err();
        assert_eq!(mismatch.code(), "upload_key_invalid");
        assert!(mismatch.message().contains("fingerprint mismatch"));

        let empty = encrypt_upload_bundle_with_public_key_pem(
            &json!({"oauth_token": "tok"}),
            pub_pem,
            "key-1",
            "",
            "claude",
            101,
        )
        .unwrap_err();
        assert_eq!(empty.code(), "upload_key_invalid");
    }
}
