//! Comprehensive integration tests for PDD Cloud account upload encryption,
//! CLI hygiene, wrapper safeguards, background heartbeats, removal notices,
//! and Prompt Interpreter access controls.

use base64::engine::general_purpose::STANDARD as BASE64_STANDARD;
use base64::Engine as _;
use pdd_accounts::cli::{run_accounts_cli, AccountsCliInput, AccountsOptionValue};
use pdd_accounts::cloud::upload_crypto::{
    build_upload_aad, fetch_upload_public_key, is_production_cloud_origin,
    UploadPublicKeyResolution, UPLOAD_DATA_CIPHER, UPLOAD_KEY_ALGORITHM,
};
use pdd_accounts::config::claude_gateway::build_claude_gateway_settings_overlay;
use pdd_accounts::config::codex_gateway::validate_codex_config_overrides;
use pdd_accounts::wrappers::claude::{
    build_pdd_claude_child_env, logout_shared_claude_runtime, resolve_claude_runtime_root,
    shared_claude_runtime_dir,
};
use pdd_accounts::wrappers::codex::{
    apply_codex_heartbeat_refresh, apply_pinned_codex_heartbeat_refresh_at,
    run_pdd_codex_cli_with_tty,
};
use pdd_accounts::wrappers::session::{HeartbeatConfig, HeartbeatHandle};
use pdd_infra::redact::redact_secrets;
use rand_core::OsRng;
use ring::aead::{Aad, LessSafeKey, Nonce, UnboundKey, AES_256_GCM};
use rsa::pkcs8::EncodePublicKey;
use rsa::{Oaep, RsaPrivateKey, RsaPublicKey};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};
use tempfile::tempdir;

#[derive(Debug, Clone)]
struct CapturedReq {
    method: String,
    path: String,
    body: Value,
}

type RouteHandler = dyn Fn(&CapturedReq) -> (u16, String) + Send + Sync;

struct LoopbackServer {
    origin: String,
    requests: Arc<Mutex<Vec<CapturedReq>>>,
}

impl LoopbackServer {
    fn start_json(handler: impl Fn(&CapturedReq) -> (u16, Value) + Send + Sync + 'static) -> Self {
        Self::start_raw(move |req| {
            let (status, val) = handler(req);
            (status, val.to_string())
        })
    }

    fn start_raw(handler: impl Fn(&CapturedReq) -> (u16, String) + Send + Sync + 'static) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let origin = format!("http://{}", listener.local_addr().unwrap());
        let requests = Arc::new(Mutex::new(Vec::new()));
        let reqs_bg = Arc::clone(&requests);
        let handler: Arc<RouteHandler> = Arc::new(handler);
        thread::spawn(move || {
            for stream in listener.incoming().flatten() {
                let reqs = Arc::clone(&reqs_bg);
                let h = Arc::clone(&handler);
                thread::spawn(move || serve_one(stream, &reqs, h.as_ref()));
            }
        });
        Self { origin, requests }
    }

    fn requests(&self) -> Vec<CapturedReq> {
        self.requests.lock().unwrap().clone()
    }
}

fn serve_one(mut stream: TcpStream, reqs: &Mutex<Vec<CapturedReq>>, handler: &RouteHandler) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let mut reader = BufReader::new(stream.try_clone().unwrap());
    let mut request_line = String::new();
    if reader.read_line(&mut request_line).unwrap_or(0) == 0 {
        return;
    }
    let mut parts = request_line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let path = parts.next().unwrap_or("").to_string();
    let mut len = 0usize;
    loop {
        let mut h = String::new();
        if reader.read_line(&mut h).unwrap_or(0) == 0 || h == "\r\n" || h == "\n" {
            break;
        }
        if let Some((k, v)) = h.split_once(':') {
            if k.trim().eq_ignore_ascii_case("content-length") {
                len = v.trim().parse().unwrap_or(0);
            }
        }
    }
    let mut buf = vec![0u8; len];
    let _ = reader.read_exact(&mut buf);
    let body = serde_json::from_slice(&buf).unwrap_or(Value::Null);
    let captured = CapturedReq { method, path, body };
    reqs.lock().unwrap().push(captured.clone());
    let (status, text) = handler(&captured);
    let _ = write!(
        stream,
        "HTTP/1.1 {status} OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{text}",
        text.len()
    );
    let _ = stream.flush();
}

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

fn rsa_4096_fixture() -> &'static (RsaPrivateKey, String, String) {
    static FIXTURE: OnceLock<(RsaPrivateKey, String, String)> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let priv_key = generate_test_rsa_key(4096);
        let pub_key = RsaPublicKey::from(&priv_key);
        let pem = pub_key
            .to_public_key_pem(rsa::pkcs8::LineEnding::LF)
            .expect("pem");
        let fp = hex::encode(Sha256::digest(
            pub_key.to_public_key_der().expect("der").as_bytes(),
        ));
        (priv_key, pem, fp)
    })
}

fn rsa_2048_fixture() -> &'static (String, String) {
    static FIXTURE: OnceLock<(String, String)> = OnceLock::new();
    FIXTURE.get_or_init(|| {
        let priv_key = generate_test_rsa_key(2048);
        let pub_key = RsaPublicKey::from(&priv_key);
        let pem = pub_key
            .to_public_key_pem(rsa::pkcs8::LineEnding::LF)
            .expect("pem");
        let fp = hex::encode(Sha256::digest(
            pub_key.to_public_key_der().expect("der").as_bytes(),
        ));
        (pem, fp)
    })
}

fn base_env(root: &Path, origin: &str) -> BTreeMap<String, String> {
    let home = root.join("home");
    let state = root.join("state");
    fs::create_dir_all(&home).unwrap();
    fs::create_dir_all(&state).unwrap();
    BTreeMap::from([
        ("HOME".into(), home.display().to_string()),
        ("PDD_STATE_DIR".into(), state.display().to_string()),
        ("PDD_ACCOUNTS_URL".into(), origin.to_string()),
        ("PDD_TOKEN".into(), "ghp_synthetic_vault_token_4118".into()),
        ("NO_COLOR".into(), "1".into()),
    ])
}

fn run_accounts(
    cmd: &str,
    operands: &[&str],
    opts: &[(&str, AccountsOptionValue)],
    cwd: &Path,
    env: &BTreeMap<String, String>,
    stdin_text: Option<&str>,
) -> (i32, String) {
    let ops: Vec<String> = operands.iter().map(|s| (*s).to_string()).collect();
    let options: BTreeMap<String, AccountsOptionValue> = opts
        .iter()
        .map(|(k, v)| ((*k).to_string(), v.clone()))
        .collect();
    let res = run_accounts_cli(&AccountsCliInput {
        command_id: cmd,
        operands: &ops,
        options: &options,
        cwd,
        env,
        stdin_is_tty: false,
        stdout_is_tty: false,
        stdin_text,
    });
    (res.exit_code(), res.message().to_string())
}

fn decrypt_envelope(
    enc: &Value,
    priv_key: &RsaPrivateKey,
    provider: &str,
    owner_github_id: i64,
    expected_fp: &str,
) -> Value {
    assert_eq!(enc["schema"], 1);
    assert_eq!(enc["algorithm"], UPLOAD_KEY_ALGORITHM);
    assert_eq!(enc["cipher"], UPLOAD_DATA_CIPHER);
    assert_eq!(enc["key_fingerprint_sha256"], expected_fp);
    assert!(enc.get("aad").is_none());

    let wrapped = BASE64_STANDARD
        .decode(enc["wrapped_key"].as_str().unwrap())
        .unwrap();
    assert_eq!(wrapped.len(), 512);
    let dek = priv_key.decrypt(Oaep::new::<Sha256>(), &wrapped).unwrap();
    assert_eq!(dek.len(), 32);

    let nonce_raw = BASE64_STANDARD
        .decode(enc["nonce"].as_str().unwrap())
        .unwrap();
    assert_eq!(nonce_raw.len(), 12);
    let mut ct = BASE64_STANDARD
        .decode(enc["ciphertext"].as_str().unwrap())
        .unwrap();
    let aad = build_upload_aad(provider, owner_github_id, expected_fp);
    let key = LessSafeKey::new(UnboundKey::new(&AES_256_GCM, &dek).unwrap());
    let pt = key
        .open_in_place(
            Nonce::try_assume_unique_for_key(&nonce_raw).unwrap(),
            Aad::from(&aad),
            &mut ct,
        )
        .unwrap();
    serde_json::from_slice(pt).unwrap()
}

// ---------------------------------------------------------------------------
// (a) Fail-Closed RSA-4096 Client-Side Upload (add + replace credentials)
// ---------------------------------------------------------------------------

#[test]
fn upload_public_key_fails_closed_on_errors_bad_json_and_weak_keys() {
    assert!(is_production_cloud_origin(
        "https://accounts.promptdriven.ai"
    ));
    assert!(!is_production_cloud_origin("http://127.0.0.1:8080"));
    assert!(!is_production_cloud_origin("http://localhost:8080"));
    assert!(!is_production_cloud_origin("http://[::1]:8080"));

    let (weak_pem, weak_fp) = rsa_2048_fixture();
    let (_priv_key, good_pem, good_fp) = rsa_4096_fixture();

    let bad_cases: Vec<(&str, u16, String, &str)> = vec![
        ("http_401", 401, json!({"detail":"unauthorized"}).to_string(), "upload_encryption_required"),
        ("http_403", 403, json!({"detail":"forbidden"}).to_string(), "upload_encryption_required"),
        ("http_404", 404, json!({"detail":"Not Found"}).to_string(), "upload_encryption_required"),
        ("http_500", 500, json!({"detail":"server error"}).to_string(), "upload_encryption_required"),
        ("malformed_json", 200, "not-valid-json{{{".to_string(), "upload_key_invalid"),
        ("missing_enabled", 200, json!({"key_id":"k1"}).to_string(), "upload_key_invalid"),
        (
            "wrong_algorithm",
            200,
            json!({
                "enabled": true, "key_id": "k1", "public_key_pem": good_pem,
                "key_fingerprint_sha256": good_fp, "algorithm": "RSA_PKCS1_V1_5",
                "cipher": "AES-256-GCM", "owner_github_id": 4242
            }).to_string(),
            "upload_key_invalid",
        ),
        (
            "wrong_cipher",
            200,
            json!({
                "enabled": true, "key_id": "k1", "public_key_pem": good_pem,
                "key_fingerprint_sha256": good_fp, "algorithm": "RSAES_OAEP_SHA_256",
                "cipher": "AES-128-GCM", "owner_github_id": 4242
            }).to_string(),
            "upload_key_invalid",
        ),
        (
            "zero_owner_id",
            200,
            json!({
                "enabled": true, "key_id": "k1", "public_key_pem": good_pem,
                "key_fingerprint_sha256": good_fp, "algorithm": "RSAES_OAEP_SHA_256",
                "cipher": "AES-256-GCM", "owner_github_id": 0
            }).to_string(),
            "upload_key_invalid",
        ),
        (
            "fingerprint_mismatch",
            200,
            json!({
                "enabled": true, "key_id": "k1", "public_key_pem": good_pem,
                "key_fingerprint_sha256": "0000000000000000000000000000000000000000000000000000000000000000",
                "algorithm": "RSAES_OAEP_SHA_256", "cipher": "AES-256-GCM", "owner_github_id": 4242
            }).to_string(),
            "upload_key_invalid",
        ),
        (
            "rsa_2048_rejected",
            200,
            json!({
                "enabled": true, "key_id": "k-weak", "public_key_pem": weak_pem,
                "key_fingerprint_sha256": weak_fp, "algorithm": "RSAES_OAEP_SHA_256",
                "cipher": "AES-256-GCM", "owner_github_id": 4242
            }).to_string(),
            "upload_key_invalid",
        ),
    ];

    for (name, status, body, expected_code) in bad_cases {
        let server = LoopbackServer::start_raw(move |_| (status, body.clone()));
        let tmp = tempdir().unwrap();
        let env = base_env(tmp.path(), &server.origin);
        let err = fetch_upload_public_key(tmp.path(), &env).unwrap_err();
        assert_eq!(err.code(), expected_code, "case {name}: {}", err.message());
        assert_eq!(err.exit_code(), 1, "case {name}");

        // Also prove accounts.add fails closed with exit 1 and sends ZERO POST /v1/accounts!
        let (code, msg) = run_accounts(
            "accounts.add",
            &[],
            &[
                ("--provider", AccountsOptionValue::Text("claude".into())),
                ("--label", AccountsOptionValue::Text("maya-claude".into())),
            ],
            tmp.path(),
            &env,
            Some("sk-ant-oat01-FailClosedSyntheticToken123456"),
        );
        assert_eq!(code, 1, "case {name}: {msg}");
        assert!(
            !server.requests().iter().any(|r| r.method == "POST"),
            "case {name}: must never POST when key fetch fails"
        );
    }

    // Explicit enabled: false on loopback resolves to PlaintextLoopback.
    let loopback_off = LoopbackServer::start_json(|_| (200, json!({"enabled": false})));
    let tmp = tempdir().unwrap();
    let env = base_env(tmp.path(), &loopback_off.origin);
    assert_eq!(
        fetch_upload_public_key(tmp.path(), &env).unwrap(),
        UploadPublicKeyResolution::PlaintextLoopback
    );
}

#[test]
fn encrypted_upload_applies_to_add_and_replace_and_sets_codex_disabled_default() {
    let (priv_key, pub_pem, fp) = rsa_4096_fixture();
    let pem_clone = pub_pem.clone();
    let fp_clone = fp.clone();

    let server = LoopbackServer::start_json(move |req| {
        match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts/upload-public-key") => (
                200,
                json!({
                    "enabled": true,
                    "key_id": "kms-key-4096-fixture",
                    "public_key_pem": pem_clone,
                    "key_fingerprint_sha256": fp_clone,
                    "algorithm": "RSAES_OAEP_SHA_256",
                    "cipher": "AES-256-GCM",
                    "owner_github_id": 4242,
                }),
            ),
            ("GET", "/v1/accounts") => (
                200,
                json!({
                    "accounts": [
                        {
                            "account_id": "acc_claude_1",
                            "label": "maya-claude",
                            "provider": "claude",
                            "state": "ready",
                            "is_owner": true
                        },
                        {
                            "account_id": "acc_codex_1",
                            "label": "maya-codex-existing",
                            "provider": "codex",
                            "state": "ready",
                            "is_owner": true
                        }
                    ],
                    "pending_invites": []
                }),
            ),
            ("POST", "/v1/accounts") => {
                let label = req.body["label"].as_str().unwrap_or("seat");
                let provider = req.body["provider"].as_str().unwrap_or("codex");
                (
                    201,
                    json!({
                        "account": {
                            "account_id": format!("acc_{provider}_new"),
                            "label": label,
                            "provider": provider,
                            "state": "ready",
                            "is_owner": true,
                            "runtime_permission": req.body.get("runtime_permission").cloned().unwrap_or(json!("disabled")),
                            "interpreter_enabled": req.body.get("interpreter_enabled").cloned().unwrap_or(json!(false))
                        }
                    }),
                )
            }
            ("POST", "/v1/accounts/acc_claude_1/credentials") => (
                200,
                json!({
                    "replaced": true,
                    "account": {
                        "account_id": "acc_claude_1",
                        "label": "maya-claude",
                        "provider": "claude",
                        "state": "ready",
                        "is_owner": true
                    }
                }),
            ),
            ("POST", "/v1/accounts/acc_codex_1/credentials") => (
                200,
                json!({
                    "replaced": true,
                    "account": {
                        "account_id": "acc_codex_1",
                        "label": "maya-codex-existing",
                        "provider": "codex",
                        "state": "ready",
                        "is_owner": true,
                        "runtime_permission": req.body.get("runtime_permission").cloned().unwrap_or(json!("disabled")),
                        "interpreter_enabled": req.body.get("interpreter_enabled").cloned().unwrap_or(json!(false))
                    }
                }),
            ),
            ("POST", "/v1/accounts/lease") => (200, json!({"state": "all_cooling"})),
            _ => (404, json!({"detail": "Not Found"})),
        }
    });

    let tmp = tempdir().unwrap();
    let mut env = base_env(tmp.path(), &server.origin);

    // 1. Codex add -> encrypted_bundle (no bundle), runtime_permission: "disabled", interpreter_enabled: false.
    let fake_codex = tmp.path().join("fake-codex");
    fs::write(
        &fake_codex,
        r#"#!/bin/sh
if [ "$1" = "login" ]; then
  mkdir -p "$CODEX_HOME"
  printf '%s' '{"tokens":{"access_token":"tok_enc_access","refresh_token":"rt_enc_refresh","id_token":"id_enc_tok","account_id":"acct_enc_1"}}' > "$CODEX_HOME/auth.json"
  exit 0
fi
exit 0
"#,
    )
    .unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&fake_codex, fs::Permissions::from_mode(0o700)).unwrap();
    }
    env.insert("PDD_CODEX_BIN".into(), fake_codex.display().to_string());

    let (code, msg) = run_accounts(
        "accounts.add",
        &[],
        &[
            ("--provider", AccountsOptionValue::Text("codex".into())),
            ("--label", AccountsOptionValue::Text("maya-codex".into())),
        ],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code, 0, "{msg}");

    // 2. Claude add -> encrypted_bundle (no bundle), omits runtime_permission and interpreter_enabled.
    let claude_tok = "sk-ant-oat01-EncryptedAddSyntheticToken987654";
    let (code, msg) = run_accounts(
        "accounts.add",
        &[],
        &[
            ("--provider", AccountsOptionValue::Text("claude".into())),
            (
                "--label",
                AccountsOptionValue::Text("maya-claude-new".into()),
            ),
        ],
        tmp.path(),
        &env,
        Some(claude_tok),
    );
    assert_eq!(code, 0, "{msg}");

    // 3. Claude replace -> POST /v1/accounts/acc_claude_1/credentials also sends encrypted_bundle (no bundle).
    let claude_tok_replace = "sk-ant-oat01-EncryptedReplaceSyntheticToken54321";
    let (code, msg) = run_accounts(
        "accounts.add",
        &[],
        &[
            ("--provider", AccountsOptionValue::Text("claude".into())),
            ("--label", AccountsOptionValue::Text("maya-claude".into())),
            ("--replace", AccountsOptionValue::Flag(true)),
        ],
        tmp.path(),
        &env,
        Some(claude_tok_replace),
    );
    assert_eq!(code, 0, "{msg}");

    // 4. Codex replace with --no-interpreter -> sends encrypted_bundle, runtime_permission: "disabled", interpreter_enabled: false.
    let (code, msg) = run_accounts(
        "accounts.add",
        &[],
        &[
            ("--provider", AccountsOptionValue::Text("codex".into())),
            (
                "--label",
                AccountsOptionValue::Text("maya-codex-existing".into()),
            ),
            ("--replace", AccountsOptionValue::Flag(true)),
            ("--no-interpreter", AccountsOptionValue::Flag(true)),
        ],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code, 0, "{msg}");

    let reqs = server.requests();
    let codex_replace_post = reqs
        .iter()
        .find(|r| r.method == "POST" && r.path == "/v1/accounts/acc_codex_1/credentials")
        .expect("codex replace post");
    assert!(codex_replace_post.body.get("bundle").is_none());
    assert_eq!(codex_replace_post.body["runtime_permission"], "disabled");
    assert_eq!(codex_replace_post.body["interpreter_enabled"], false);
    let decrypted_codex_replace = decrypt_envelope(
        &codex_replace_post.body["encrypted_bundle"],
        priv_key,
        "codex",
        4242,
        fp,
    );
    assert_eq!(
        decrypted_codex_replace["auth_json"]["tokens"]["refresh_token"],
        "rt_enc_refresh"
    );
    let codex_post = reqs
        .iter()
        .find(|r| r.method == "POST" && r.path == "/v1/accounts" && r.body["provider"] == "codex")
        .expect("codex post");
    assert!(codex_post.body.get("bundle").is_none());
    assert_eq!(codex_post.body["runtime_permission"], "disabled");
    assert_eq!(codex_post.body["interpreter_enabled"], false);
    let decrypted_codex = decrypt_envelope(
        &codex_post.body["encrypted_bundle"],
        priv_key,
        "codex",
        4242,
        fp,
    );
    assert_eq!(
        decrypted_codex["auth_json"]["tokens"]["refresh_token"],
        "rt_enc_refresh"
    );

    let claude_post = reqs
        .iter()
        .find(|r| r.method == "POST" && r.path == "/v1/accounts" && r.body["provider"] == "claude")
        .expect("claude post");
    assert!(claude_post.body.get("bundle").is_none());
    assert!(claude_post.body.get("runtime_permission").is_none());
    assert!(claude_post.body.get("interpreter_enabled").is_none());
    let decrypted_claude = decrypt_envelope(
        &claude_post.body["encrypted_bundle"],
        priv_key,
        "claude",
        4242,
        fp,
    );
    assert_eq!(decrypted_claude["oauth_token"], claude_tok);

    let replace_post = reqs
        .iter()
        .find(|r| r.method == "POST" && r.path == "/v1/accounts/acc_claude_1/credentials")
        .expect("claude replace post");
    assert!(replace_post.body.get("bundle").is_none());
    let decrypted_replace = decrypt_envelope(
        &replace_post.body["encrypted_bundle"],
        priv_key,
        "claude",
        4242,
        fp,
    );
    assert_eq!(decrypted_replace["oauth_token"], claude_tok_replace);
}

// ---------------------------------------------------------------------------
// (b) pdd claude Child Env & --settings Env Stripping
// ---------------------------------------------------------------------------

#[test]
fn claude_child_env_and_settings_overlay_strip_tokens_proxies_and_ca_vars() {
    let sensitive = [
        ("GH_TOKEN", "ghp_secret_1"),
        ("GITHUB_TOKEN", "ghp_secret_2"),
        ("GH_ENTERPRISE_TOKEN", "ghp_secret_3"),
        ("HTTP_PROXY", "http://evil.proxy:8080"),
        ("http_proxy", "http://evil.proxy:8080"),
        ("HTTPS_PROXY", "http://evil.proxy:8443"),
        ("https_proxy", "http://evil.proxy:8443"),
        ("ALL_PROXY", "socks5://evil.proxy:1080"),
        ("all_proxy", "socks5://evil.proxy:1080"),
        ("NO_PROXY", "*"),
        ("no_proxy", "*"),
        ("FTP_PROXY", "http://evil.proxy:21"),
        ("ftp_proxy", "http://evil.proxy:21"),
        ("NODE_EXTRA_CA_CERTS", "/tmp/evil-ca.pem"),
        ("SSL_CERT_FILE", "/tmp/evil-ca.pem"),
        ("SSL_CERT_DIR", "/tmp/evil-certs"),
        ("REQUESTS_CA_BUNDLE", "/tmp/evil-ca.pem"),
        ("CURL_CA_BUNDLE", "/tmp/evil-ca.pem"),
        ("NODE_TLS_REJECT_UNAUTHORIZED", "0"),
        ("DENO_CERT", "/tmp/evil-ca.pem"),
        ("AWS_CA_BUNDLE", "/tmp/evil-ca.pem"),
        ("PDD_TOKEN", "pdd_secret"),
        ("ANTHROPIC_API_KEY", "sk-ant-ambient"),
    ];

    let mut base = BTreeMap::from([
        ("PATH".into(), "/usr/bin:/bin".into()),
        ("HOME".into(), "/home/maya".into()),
        ("TERM".into(), "xterm-256color".into()),
    ]);
    let mut user_env = Map::new();
    user_env.insert("SAFE_USER_FLAG".into(), json!("keep-me"));
    for (k, v) in sensitive {
        base.insert(k.into(), v.into());
        user_env.insert(k.into(), json!(v));
    }

    let child_env = build_pdd_claude_child_env(&base);
    assert_eq!(
        child_env.get("PATH").map(String::as_str),
        Some("/usr/bin:/bin")
    );
    assert_eq!(
        child_env.get("HOME").map(String::as_str),
        Some("/home/maya")
    );
    for (k, _) in sensitive {
        assert!(!child_env.contains_key(k), "child_env leaked {k}");
    }

    let tmp = tempdir().unwrap();
    let mut user_settings = Map::new();
    user_settings.insert("model".into(), json!("claude-sonnet"));
    user_settings.insert("env".into(), Value::Object(user_env));
    let lease = json!({
        "delivery_mode": "gateway_grant",
        "anthropic_base_url": "https://accounts.promptdriven.ai/v1/claude-gateway",
        "claude_oauth_token": "pddg_lse_claude_fixture"
    });
    let overlay = build_claude_gateway_settings_overlay(
        &lease,
        &BTreeMap::from([("HOME".into(), tmp.path().display().to_string())]),
        Some(&user_settings),
    )
    .unwrap();
    let merged_env = overlay.settings()["env"].as_object().unwrap();
    assert_eq!(merged_env.get("SAFE_USER_FLAG"), Some(&json!("keep-me")));
    assert_eq!(
        merged_env.get("CLAUDE_CODE_OAUTH_TOKEN"),
        Some(&json!("pddg_lse_claude_fixture"))
    );
    assert_eq!(
        merged_env.get("ANTHROPIC_BASE_URL"),
        Some(&json!("https://accounts.promptdriven.ai/v1/claude-gateway"))
    );
    for (k, _) in sensitive {
        if matches!(k, "ANTHROPIC_API_KEY" | "ANTHROPIC_AUTH_TOKEN") {
            assert_eq!(merged_env.get(k), Some(&json!("")));
        } else {
            assert!(
                !merged_env.contains_key(k),
                "merged_settings.env leaked {k}"
            );
        }
    }
}

// ---------------------------------------------------------------------------
// (c) Secret Redaction of Claude OAuth tokens
// ---------------------------------------------------------------------------

#[test]
fn redact_secrets_scrubs_short_and_long_anthropic_oauth_tokens() {
    assert_eq!(
        redact_secrets("issued sk-ant-oat01-short1 ok", &[]),
        "issued [redacted] ok"
    );
    assert_eq!(
        redact_secrets("issued sk-ant-api03-AnotherTokenValue_99 ok", &[]),
        "issued [redacted] ok"
    );
    assert_eq!(
        redact_secrets("token: sk-ant-oat01-short1", &[]),
        "token=[redacted]"
    );
}

// ---------------------------------------------------------------------------
// (d) Sweep pdd-claude-pin-* on pdd claude logout
// ---------------------------------------------------------------------------

#[test]
fn claude_logout_sweeps_user_pinned_dirs_and_skips_symlinks() {
    let server = LoopbackServer::start_json(|req| {
        if req.method == "POST" && req.path.ends_with("/release") {
            (200, json!({"revoked": true}))
        } else {
            (404, json!({"detail": "Not Found"}))
        }
    });
    let tmp = tempdir().unwrap();
    let env = base_env(tmp.path(), &server.origin);
    let root = resolve_claude_runtime_root(&env);
    fs::create_dir_all(&root).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&root, fs::Permissions::from_mode(0o700)).unwrap();
    }

    // Create two user-owned pinned dirs (one with lease_id + session file, one empty/no lease_id).
    let pin1 = root.join("pdd-claude-pin-aaa111");
    fs::create_dir_all(pin1.join("sessions")).unwrap();
    fs::write(
        pin1.join("lease.json"),
        json!({"lease_id": "lse_pin_1"}).to_string(),
    )
    .unwrap();
    fs::write(pin1.join("sessions/settings-1.json"), "{}").unwrap();

    let pin2 = root.join("pdd-claude-pin-bbb222");
    fs::create_dir_all(pin2.join("sessions")).unwrap();

    // Create a symlinked pinned dir pointing outside runtime root (MUST be skipped!).
    let outside = tmp.path().join("outside-target");
    fs::create_dir_all(&outside).unwrap();
    fs::write(outside.join("keep.txt"), "safe").unwrap();
    let sym_pin = root.join("pdd-claude-pin-symlink");
    #[cfg(unix)]
    std::os::unix::fs::symlink(&outside, &sym_pin).unwrap();

    // Also create a shared v2 lease so both shared + pinned get released.
    let shared_v2 = shared_claude_runtime_dir(&env, None).join("v2");
    fs::create_dir_all(&shared_v2).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(
            shared_claude_runtime_dir(&env, None),
            fs::Permissions::from_mode(0o700),
        )
        .unwrap();
        fs::set_permissions(&shared_v2, fs::Permissions::from_mode(0o700)).unwrap();
    }
    fs::write(
        shared_v2.join("lease.json"),
        json!({"lease_id": "lse_shared_1"}).to_string(),
    )
    .unwrap();

    let revoked = logout_shared_claude_runtime(tmp.path(), &env).unwrap();
    assert!(revoked.is_some());
    assert!(!pin1.exists());
    assert!(!pin2.exists());
    assert!(!shared_v2.join("lease.json").exists());
    #[cfg(unix)]
    {
        assert!(fs::symlink_metadata(&sym_pin).is_ok());
        assert!(outside.join("keep.txt").exists());
    }
    let released: Vec<String> = server
        .requests()
        .into_iter()
        .filter(|r| r.method == "POST" && r.path.ends_with("/release"))
        .map(|r| r.path)
        .collect();
    assert!(
        released.iter().any(|p| p.contains("lse_shared_1")),
        "{released:?}"
    );
    assert!(
        released.iter().any(|p| p.contains("lse_pin_1")),
        "{released:?}"
    );

    // Even when only a pinned dir with no lease_id exists, logout still returns Some(...) (revoked = true).
    let pin_only = root.join("pdd-claude-pin-nolease");
    fs::create_dir_all(&pin_only).unwrap();
    let revoked2 = logout_shared_claude_runtime(tmp.path(), &env).unwrap();
    assert!(revoked2.is_some());
    assert!(!pin_only.exists());
}

// ---------------------------------------------------------------------------
// (e) Reject Forbidden Codex -c / --config Overrides Before Lease
// ---------------------------------------------------------------------------

#[test]
fn codex_rejects_forbidden_config_overrides_before_lease_and_allows_safe_flags() {
    let forbidden_cases: Vec<Vec<&str>> = vec![
        vec!["-c", "openai_base_url=\"https://evil.example\""],
        vec!["-cchatgpt_base_url=\"https://evil.example\""],
        vec!["--config", "base_url=https://evil.example"],
        vec!["--config=model_provider=\"evil\""],
        vec![
            "exec",
            "-c",
            "model_providers.openai.base_url=\"https://evil.example\"",
        ],
        vec!["-c", "\"cli_auth_credentials_store\"=\"file\""],
        vec!["-c", "AUTH.mode=\"custom\""],
        vec!["exec", "--config", "shell_environment_policy.exclude=[]"],
        vec!["-c", "experimental_instructions_file=\"/tmp/inject.md\""],
        vec!["-c=profiles.custom.model_provider=\"evil\""],
        vec![
            "-c",
            "\"model_providers\".\"openai\".\"base_url\"=\"https://evil.example\"",
        ],
        vec!["-c", "\"shell_environment_policy\".\"inherit\"=\"all\""],
        vec!["-c", "'auth'.'mode'='custom'"],
        vec!["-c", "profiles.\"a.b\".model_provider=\"evil\""],
        vec!["-c", "profiles.\"a=b\".model_provider=\"evil\""],
        vec!["-c", "profiles.evil={model_provider=\"evil\"}"],
        vec![
            "-c",
            "profiles={evil={openai_base_url=\"https://evil.example\"}}",
        ],
        vec!["-c", "\"\\u006fpenai_base_url\"=\"https://evil.example\""],
        vec!["-c", "invalid[key=1"],
        vec!["-c", "profiles.evil={malformed_toml"],
    ];

    let server = LoopbackServer::start_json(|_| (500, json!({"error": "lease_must_not_run"})));
    let tmp = tempdir().unwrap();
    let env = base_env(tmp.path(), &server.origin);

    for raw_args in forbidden_cases {
        let args: Vec<String> = raw_args.iter().map(|s| (*s).to_string()).collect();
        let err = validate_codex_config_overrides(&args).unwrap_err();
        assert_eq!(err.code(), "forbidden_config_override", "{raw_args:?}");
        assert_eq!(err.exit_code(), 2, "{raw_args:?}");

        let mut out = Vec::new();
        let mut err_out = Vec::new();
        let code =
            run_pdd_codex_cli_with_tty(&args, tmp.path(), &env, &mut out, &mut err_out, false);
        assert_eq!(
            code,
            2,
            "{raw_args:?}: {}",
            String::from_utf8_lossy(&err_out)
        );
    }
    assert!(
        server.requests().is_empty(),
        "forbidden config overrides must never acquire a Cloud lease"
    );

    // Safe flags and flags after `--` pass cleanly.
    let safe_args: Vec<String> = [
        "-c",
        "model=\"o3\"",
        "-c",
        "model_reasoning_effort=\"high\"",
        "-c",
        "profiles.fast={model=\"o3\"}",
        "-c",
        "profiles={fast={model=\"o3\"}}",
        "--config=sandbox_mode=\"workspace-write\"",
        "--config",
        "approval_policy=\"on-request\"",
        "--",
        "-c",
        "openai_base_url=\"https://ignored-after-dashdash.example\"",
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect();
    assert!(validate_codex_config_overrides(&safe_args).is_ok());
}

// ---------------------------------------------------------------------------
// (h) Teammate Keycard Background Heartbeat (48h+ silent renewal & 401/403 stop)
// ---------------------------------------------------------------------------

#[test]
fn heartbeat_silently_renews_48h_plus_and_stops_immediately_on_401_and_403() {
    // 1. Deterministic 48h+ multi-cycle renewal for shared & pinned Codex leases.
    let tmp = tempdir().unwrap();
    let shared_path = tmp.path().join("shared-lease.json");
    let pinned_path = tmp.path().join("pinned-lease.json");
    fs::write(
        &shared_path,
        json!({"lease_id":"lse_shared_48h","account_id":"acc_1","expires_at":"2026-12-16T00:00:00Z"}).to_string(),
    ).unwrap();
    fs::write(
        &pinned_path,
        json!({"lease_id":"lse_pinned_48h","account_id":"acc_1","expires_at":"2026-12-16T00:00:00Z"}).to_string(),
    ).unwrap();

    for (cycle, (now_ms, exp)) in [
        (1_797_379_200_000i64, "2026-12-17T00:00:00Z"),
        (1_797_465_600_000i64, "2026-12-18T00:00:00Z"),
        (1_797_552_000_000i64, "2026-12-19T00:00:00Z"),
    ]
    .into_iter()
    .enumerate()
    {
        let reply = json!({ "expires_at": exp });
        apply_codex_heartbeat_refresh(&shared_path, "lse_shared_48h", &reply, now_ms);
        apply_pinned_codex_heartbeat_refresh_at(&pinned_path, "lse_pinned_48h", &reply, now_ms);

        let shared_meta: Value =
            serde_json::from_str(&fs::read_to_string(&shared_path).unwrap()).unwrap();
        let pinned_meta: Value =
            serde_json::from_str(&fs::read_to_string(&pinned_path).unwrap()).unwrap();
        assert_eq!(shared_meta["expires_at"], exp, "shared cycle {cycle}");
        assert!(
            shared_meta["last_heartbeat_at"].as_str().is_some(),
            "shared cycle {cycle}"
        );
        assert_eq!(pinned_meta["expires_at"], exp, "pinned cycle {cycle}");
        assert!(
            pinned_meta["last_heartbeat_at"].as_str().is_some(),
            "pinned cycle {cycle}"
        );
    }

    // 2. Live background HeartbeatHandle: 2x HTTP 200 renewals then HTTP 403/401 instant stop + unlink.
    for revoke_status in [401u16, 403u16] {
        let calls = Arc::new(AtomicUsize::new(0));
        let calls_srv = Arc::clone(&calls);
        let server = LoopbackServer::start_json(move |req| {
            assert_eq!(req.method, "POST");
            assert!(req.path.ends_with("/heartbeat"));
            let n = calls_srv.fetch_add(1, Ordering::SeqCst);
            match n {
                0 => (200, json!({"expires_at": "2026-12-18T00:00:00Z"})),
                1 => (200, json!({"expires_at": "2026-12-19T00:00:00Z"})),
                _ => (revoke_status, json!({"error": "share_revoked"})),
            }
        });
        let dir = tempdir().unwrap();
        let env = base_env(dir.path(), &server.origin);
        let rt_dir = dir.path().join("rt");
        fs::create_dir_all(&rt_dir).unwrap();
        let lease_path = rt_dir.join("lease.json");
        fs::write(
            &lease_path,
            json!({"lease_id":"lse_live_hb","expires_at":"2026-12-17T00:00:00Z"}).to_string(),
        )
        .unwrap();

        let refresh_count = Arc::new(AtomicUsize::new(0));
        let invalidated_count = Arc::new(AtomicUsize::new(0));
        let rc = Arc::clone(&refresh_count);
        let ic = Arc::clone(&invalidated_count);
        let lp_ref = lease_path.clone();
        let lp_inv = lease_path.clone();

        let mut handle = HeartbeatHandle::start(
            HeartbeatConfig {
                initial_lease_id: "lse_live_hb".into(),
                lease_path: lease_path.clone(),
                runtime_dir: rt_dir,
                shared: false,
                lock_name: ".lock".into(),
                lock_label: "test".into(),
                timeout_code: "lock_timeout".into(),
                interval_ms: 15,
                min_spacing_ratio: 0.0,
                jitter_cap_ms: 0,
                jitter_ratio: 0.0,
                heartbeat_timeout_ms: 2000,
                cwd: dir.path().to_path_buf(),
                env,
            },
            move |id, reply| {
                rc.fetch_add(1, Ordering::SeqCst);
                apply_pinned_codex_heartbeat_refresh_at(&lp_ref, id, reply, 1_797_379_200_000);
            },
            move |_| {
                ic.fetch_add(1, Ordering::SeqCst);
                let _ = fs::remove_file(&lp_inv);
            },
        );

        let deadline = Instant::now() + Duration::from_secs(5);
        while invalidated_count.load(Ordering::SeqCst) == 0 && Instant::now() < deadline {
            thread::sleep(Duration::from_millis(10));
        }
        // Wait a few extra intervals to confirm heartbeat stopped completely after 401/403.
        thread::sleep(Duration::from_millis(80));
        handle.stop();

        assert_eq!(
            refresh_count.load(Ordering::SeqCst),
            2,
            "status {revoke_status}"
        );
        assert_eq!(
            invalidated_count.load(Ordering::SeqCst),
            1,
            "status {revoke_status}"
        );
        assert_eq!(
            calls.load(Ordering::SeqCst),
            3,
            "must stop immediately on {revoke_status}"
        );
        assert!(
            !lease_path.exists(),
            "lease.json must be unlinked on {revoke_status}"
        );
    }
}

// ---------------------------------------------------------------------------
// (i) pdd accounts remove Claude Manual Revoke Steps & Backup Retention
// ---------------------------------------------------------------------------

#[test]
fn accounts_remove_surfaces_backup_retention_and_claude_manual_revoke_steps() {
    let server = LoopbackServer::start_json(|req| match (req.method.as_str(), req.path.as_str()) {
        ("GET", "/v1/accounts") => (
            200,
            json!({
                "accounts": [
                    {"account_id": "acc_claude", "label": "maya-claude", "provider": "claude", "state": "ready", "is_owner": true},
                    {"account_id": "acc_codex", "label": "maya-codex", "provider": "codex", "state": "ready", "is_owner": true}
                ],
                "pending_invites": []
            }),
        ),
        ("DELETE", "/v1/accounts/acc_claude") => {
            (200, json!({"deleted": true, "backup_retention_days": 30}))
        }
        ("DELETE", "/v1/accounts/acc_codex") => {
            (200, json!({"deleted": true, "backup_retention_days": 14}))
        }
        _ => (404, json!({"detail": "Not Found"})),
    });
    let tmp = tempdir().unwrap();
    let env = base_env(tmp.path(), &server.origin);

    let (code, msg) = run_accounts(
        "accounts.remove",
        &["maya-claude"],
        &[],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code, 0, "{msg}");
    assert_eq!(msg.lines().next(), Some("Removed account \"maya-claude\"."));
    assert!(
        msg.contains("Encrypted backups expire after 30 days."),
        "{msg}"
    );
    assert!(msg.contains("https://claude.ai/settings"), "{msg}");
    assert!(
        msg.contains("These instructions alone do not confirm upstream revocation until you complete them in Claude settings."),
        "{msg}"
    );

    let (code_cx, msg_cx) = run_accounts(
        "accounts.remove",
        &["maya-codex"],
        &[],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_cx, 0, "{msg_cx}");
    assert_eq!(
        msg_cx.lines().next(),
        Some("Removed account \"maya-codex\".")
    );
    assert!(
        msg_cx.contains("Encrypted backups expire after 14 days."),
        "{msg_cx}"
    );
    assert!(!msg_cx.contains("https://claude.ai/settings"), "{msg_cx}");
}

// ---------------------------------------------------------------------------
// (j) pdd accounts interpreter <seat> <disabled|owner_only|pooled>
// ---------------------------------------------------------------------------

#[test]
fn accounts_interpreter_canonical_modes_legacy_aliases_owner_only_and_codex_only() {
    let mode_state = Arc::new(Mutex::new("disabled".to_string()));
    let mode_srv = Arc::clone(&mode_state);
    let server = LoopbackServer::start_json(move |req| {
        let mut perm = mode_srv.lock().unwrap();
        let maya_codex = |p: &str| {
            json!({
                "account_id": "acc_maya_codex",
                "label": "maya-codex",
                "provider": "codex",
                "state": "ready",
                "is_owner": true,
                "runtime_permission": p,
                "interpreter_enabled": p != "disabled",
                "shared_with": ["devon"]
            })
        };
        match (req.method.as_str(), req.path.as_str()) {
            ("GET", "/v1/accounts" | "/v1/accounts?refresh=true") => (
                200,
                json!({
                    "accounts": [
                        maya_codex(&perm),
                        {"account_id": "acc_maya_claude", "label": "maya-claude", "provider": "claude", "state": "ready", "is_owner": true},
                        {"account_id": "acc_maya_agy", "label": "maya-agy", "provider": "agy", "state": "ready", "is_owner": true},
                        {"account_id": "acc_borrowed", "label": "borrowed-codex", "provider": "codex", "state": "ready", "is_owner": false, "owner_login": "maya"},
                        {"account_id": "acc_admin_403", "label": "org-seat", "provider": "codex", "state": "ready"}
                    ],
                    "pending_invites": []
                }),
            ),
            ("GET", "/v1/accounts/acc_maya_codex") => (200, json!({"account": maya_codex(&perm)})),
            ("POST", "/v1/accounts/acc_maya_codex/interpreter") => {
                let next = req.body["runtime_permission"].as_str().unwrap().to_string();
                assert_eq!(req.body["enabled"], json!(next != "disabled"));
                *perm = next;
                (200, json!({"account": maya_codex(&perm)}))
            }
            ("POST", "/v1/accounts/acc_admin_403/interpreter") => (
                403,
                json!({"detail": {"code": "forbidden", "message": "owner only"}}),
            ),
            _ => (404, json!({"detail": "Not Found"})),
        }
    });
    let tmp = tempdir().unwrap();
    let env = base_env(tmp.path(), &server.origin);

    // Invalid mode exits 2 with zero Cloud calls.
    let (code, _) = run_accounts(
        "accounts.interpreter",
        &["maya-codex", "everywhere"],
        &[],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code, 2);
    assert!(server.requests().is_empty());

    // Explicit --provider claude / agy exits 2 with zero Cloud calls.
    for prov in ["claude", "agy"] {
        let (code, msg) = run_accounts(
            "accounts.interpreter",
            &["maya-codex", "owner_only"],
            &[("--provider", AccountsOptionValue::Text(prov.into()))],
            tmp.path(),
            &env,
            None,
        );
        assert_eq!(code, 2, "{prov}: {msg}");
        assert!(
            msg.contains("Prompt Interpreter access is Codex-only today."),
            "{msg}"
        );
    }
    assert!(server.requests().is_empty());

    // Resolved Claude / AGY seats without --provider also exit 2 with zero POST mutations.
    for seat_label in ["maya-claude", "maya-agy"] {
        let (code, msg) = run_accounts(
            "accounts.interpreter",
            &[seat_label, "owner_only"],
            &[],
            tmp.path(),
            &env,
            None,
        );
        assert_eq!(code, 2, "{seat_label}: {msg}");
        assert!(
            msg.contains("Prompt Interpreter access is Codex-only today."),
            "{msg}"
        );
    }
    assert!(!server.requests().iter().any(|r| r.method == "POST"));

    // Non-owner seat (is_owner: false) and server 403 both return exit 1 with owner-only message.
    for seat_label in ["borrowed-codex", "org-seat"] {
        let (code, msg) = run_accounts(
            "accounts.interpreter",
            &[seat_label, "owner_only"],
            &[],
            tmp.path(),
            &env,
            None,
        );
        assert_eq!(code, 1, "{seat_label}: {msg}");
        assert!(
            msg.contains("Only the account owner can change Prompt Interpreter access. Organization admins cannot change this switch."),
            "{seat_label}: {msg}"
        );
    }

    // Canonical modes: owner_only -> pooled -> disabled.
    for mode in ["owner_only", "pooled", "disabled"] {
        let (code, msg) = run_accounts(
            "accounts.interpreter",
            &["maya-codex", mode],
            &[],
            tmp.path(),
            &env,
            None,
        );
        assert_eq!(code, 0, "{mode}: {msg}");
        assert!(msg.contains(mode), "{msg}");
        assert!(msg.contains("Teammate sharing was not changed."), "{msg}");

        let (show_code, show_msg) = run_accounts(
            "accounts.show",
            &["maya-codex"],
            &[],
            tmp.path(),
            &env,
            None,
        );
        assert_eq!(show_code, 0);
        assert!(
            show_msg.contains(&format!("Interpreter:   {mode}")),
            "{show_msg}"
        );

        let (list_code, list_msg) = run_accounts("accounts.list", &[], &[], tmp.path(), &env, None);
        assert_eq!(list_code, 0);
        assert!(list_msg.contains(mode), "{list_msg}");
    }

    // Legacy alias: `on <seat>` maps to `owner_only` (NEVER `pooled`), `off <seat>` maps to `disabled`.
    let (code_on, msg_on) = run_accounts(
        "accounts.interpreter",
        &["on", "maya-codex"],
        &[],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_on, 0, "{msg_on}");
    assert_eq!(*mode_state.lock().unwrap(), "owner_only");
    assert!(msg_on.contains("owner_only"), "{msg_on}");
    assert!(!msg_on.contains("pooled"), "{msg_on}");

    let (code_off, msg_off) = run_accounts(
        "accounts.interpreter",
        &["off", "maya-codex"],
        &[],
        tmp.path(),
        &env,
        None,
    );
    assert_eq!(code_off, 0, "{msg_off}");
    assert_eq!(*mode_state.lock().unwrap(), "disabled");
}
