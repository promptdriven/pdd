// Prompt: prompts/cli/login-pool.prompt.md

//! Client-side hybrid encryption (`RSAES_OAEP_SHA_256` + `AES-256-GCM`) for
//! `POST /v1/accounts` credential uploads using the Gateway / AWS KMS public key.

use crate::cloud::client::{cloud_accounts_request, CloudRequestOptions};
use base64::engine::general_purpose::STANDARD as BASE64_STANDARD;
use base64::Engine as _;
use rand_core::OsRng;
use ring::aead::{Aad, LessSafeKey, Nonce, UnboundKey, AES_256_GCM};
use ring::rand::{SecureRandom, SystemRandom};
use rsa::pkcs8::{DecodePublicKey, EncodePublicKey};
use rsa::{Oaep, RsaPublicKey};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::Path;

pub const UPLOAD_ENVELOPE_SCHEMA: i64 = 1;
pub const UPLOAD_KEY_ALGORITHM: &str = "RSAES_OAEP_SHA_256";
pub const UPLOAD_DATA_CIPHER: &str = "AES-256-GCM";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UploadPublicKeyInfo {
    pub key_id: String,
    pub key_fingerprint_sha256: String,
    pub algorithm: String,
    pub cipher: String,
    pub public_key_pem: String,
    pub owner_github_id: i64,
}

/// Fetch the Gateway / AWS KMS upload public key (and caller `owner_github_id`).
///
/// Returns `None` cleanly when the gateway does not advertise an active upload
/// public key (older servers, local dev, or `enabled: false`).
pub fn fetch_upload_public_key(
    cwd: &Path,
    env: &BTreeMap<String, String>,
) -> Option<UploadPublicKeyInfo> {
    let resp = cloud_accounts_request(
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
    .ok()?;

    if resp.get("enabled").and_then(Value::as_bool) != Some(true) {
        return None;
    }
    let key_id = resp
        .get("key_id")
        .and_then(Value::as_str)?
        .trim()
        .to_string();
    let public_key_pem = resp
        .get("public_key_pem")
        .and_then(Value::as_str)?
        .to_string();
    let algorithm = resp
        .get("algorithm")
        .and_then(Value::as_str)
        .unwrap_or(UPLOAD_KEY_ALGORITHM)
        .trim()
        .to_string();
    let cipher = resp
        .get("cipher")
        .and_then(Value::as_str)
        .unwrap_or(UPLOAD_DATA_CIPHER)
        .trim()
        .to_string();
    let key_fingerprint_sha256 = resp
        .get("key_fingerprint_sha256")
        .and_then(Value::as_str)
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    let owner_github_id = resp.get("owner_github_id").and_then(Value::as_i64)?;

    if key_id.is_empty()
        || public_key_pem.is_empty()
        || algorithm != UPLOAD_KEY_ALGORITHM
        || cipher != UPLOAD_DATA_CIPHER
        || owner_github_id <= 0
    {
        return None;
    }

    Some(UploadPublicKeyInfo {
        key_id,
        key_fingerprint_sha256,
        algorithm,
        cipher,
        public_key_pem,
        owner_github_id,
    })
}

/// Build the exact canonical JSON AAD matching `pdd_cloud` (`build_upload_aad`).
///
/// Keys are alphabetically ordered with compact separators (`","` and `":"`):
/// `{"key_fingerprint_sha256":"...","owner_github_id":123,"provider":"codex","schema":1}`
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

/// Encrypt a credential bundle on the client using the Gateway / AWS KMS RSA public key.
pub fn encrypt_upload_bundle_with_public_key_pem(
    bundle: &Value,
    public_key_pem: &str,
    key_id: &str,
    expected_fingerprint_sha256: Option<&str>,
    provider: &str,
    owner_github_id: i64,
) -> Result<Value, String> {
    let pub_key = RsaPublicKey::from_public_key_pem(public_key_pem)
        .map_err(|e| format!("invalid gateway upload public key PEM: {e}"))?;
    let der = pub_key
        .to_public_key_der()
        .map_err(|e| format!("failed encoding upload public key DER: {e}"))?;
    let computed_fp = hex::encode(Sha256::digest(der.as_bytes()));
    if let Some(expected) = expected_fingerprint_sha256 {
        let clean = expected.trim().to_ascii_lowercase();
        if !clean.is_empty() && clean != computed_fp {
            return Err("gateway upload public key fingerprint mismatch".to_string());
        }
    }

    let plaintext = serde_json::to_vec(bundle)
        .map_err(|e| format!("failed serializing credential bundle: {e}"))?;
    if plaintext.is_empty() || plaintext.len() > 256 * 1024 {
        return Err("credential bundle size is invalid".to_string());
    }

    let rng = SystemRandom::new();
    let mut upload_dek = [0u8; 32];
    let mut nonce_bytes = [0u8; 12];
    rng.fill(&mut upload_dek)
        .map_err(|_| "CSPRNG failed generating upload DEK".to_string())?;
    rng.fill(&mut nonce_bytes)
        .map_err(|_| "CSPRNG failed generating upload nonce".to_string())?;

    let aad = build_upload_aad(provider, owner_github_id, &computed_fp);
    let unbound = UnboundKey::new(&AES_256_GCM, &upload_dek)
        .map_err(|_| "failed initializing AES-256-GCM key".to_string())?;
    let key = LessSafeKey::new(unbound);
    let nonce = Nonce::assume_unique_for_key(nonce_bytes);
    let mut in_out = plaintext;
    key.seal_in_place_append_tag(nonce, Aad::from(&aad), &mut in_out)
        .map_err(|_| "AES-256-GCM encryption failed".to_string())?;

    let mut oaep_rng = OsRng;
    let wrapped_key = pub_key
        .encrypt(&mut oaep_rng, Oaep::new::<Sha256>(), &upload_dek)
        .map_err(|e| format!("RSA-OAEP-SHA256 key wrap failed: {e}"))?;

    // Best-effort scrub of the ephemeral 32-byte upload DEK.
    upload_dek.fill(0);

    Ok(json!({
        "schema": UPLOAD_ENVELOPE_SCHEMA,
        "algorithm": UPLOAD_KEY_ALGORITHM,
        "cipher": UPLOAD_DATA_CIPHER,
        "key_id": key_id.trim(),
        "key_fingerprint_sha256": computed_fp,
        "wrapped_key": BASE64_STANDARD.encode(wrapped_key),
        "nonce": BASE64_STANDARD.encode(nonce_bytes),
        "ciphertext": BASE64_STANDARD.encode(in_out),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use rsa::RsaPrivateKey;

    #[test]
    fn hybrid_encrypt_round_trips_and_matches_canonical_aad() {
        let mut rng = OsRng;
        let priv_key = RsaPrivateKey::new(&mut rng, 2048).expect("rsa keygen");
        let pub_key = RsaPublicKey::from(&priv_key);
        let pub_pem = pub_key
            .to_public_key_pem(rsa::pkcs8::LineEnding::LF)
            .expect("pem");
        let pub_der = pub_key.to_public_key_der().expect("der");
        let fp = hex::encode(Sha256::digest(pub_der.as_bytes()));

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
            &pub_pem,
            "arn:aws:kms:us-west-2:319225353349:key/test",
            Some(&fp),
            "codex",
            101,
        )
        .expect("encrypt");

        assert_eq!(enc["schema"], 1);
        assert_eq!(enc["algorithm"], UPLOAD_KEY_ALGORITHM);
        assert_eq!(enc["cipher"], UPLOAD_DATA_CIPHER);
        assert_eq!(enc["key_fingerprint_sha256"], fp);
        assert!(!enc.to_string().contains("rt_rust_secret"));

        // Unwrap RSA-OAEP-SHA256 + AES-256-GCM to verify exact cryptographic format.
        let wrapped = BASE64_STANDARD
            .decode(enc["wrapped_key"].as_str().unwrap())
            .unwrap();
        let dek = priv_key.decrypt(Oaep::new::<Sha256>(), &wrapped).unwrap();
        assert_eq!(dek.len(), 32);

        let nonce_raw = BASE64_STANDARD
            .decode(enc["nonce"].as_str().unwrap())
            .unwrap();
        let mut ct = BASE64_STANDARD
            .decode(enc["ciphertext"].as_str().unwrap())
            .unwrap();
        let aad = build_upload_aad("codex", 101, &fp);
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
    fn fingerprint_mismatch_is_rejected() {
        let mut rng = OsRng;
        let priv_key = RsaPrivateKey::new(&mut rng, 2048).expect("rsa keygen");
        let pub_pem = RsaPublicKey::from(&priv_key)
            .to_public_key_pem(rsa::pkcs8::LineEnding::LF)
            .expect("pem");
        let err = encrypt_upload_bundle_with_public_key_pem(
            &json!({"oauth_token": "tok"}),
            &pub_pem,
            "key-1",
            Some("0000000000000000000000000000000000000000000000000000000000000000"),
            "claude",
            101,
        )
        .unwrap_err();
        assert!(err.contains("fingerprint mismatch"));
    }
}
