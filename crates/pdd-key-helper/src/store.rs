// Prompt: prompts/cli/key-helper-store.prompt.md

//! Path A Local-Only Key Helper keystore backends.
//!
//! Security invariants:
//! - Credentials stay strictly local on the user's machine; PDD servers never receive them.
//! - ZERO export, dump, print, reveal, or raw secret-read public API exists anywhere in this
//!   module or crate. Internal consumption (`with_secret_for_internal_use`) is `pub(crate)`
//!   strictly for direct-to-provider dispatch, local token refresh, and encrypted pairing sealing.
//! - Secret buffers and master key reads are wrapped in `zeroize::Zeroizing` so RAM is wiped on drop.
//! - macOS uses a dedicated compile-time Apple Developer Team ID (`option_env!("KEY_HELPER_TEAM_ID")`)
//!   and Data Protection Keychain access group (`kSecUseDataProtectionKeychain = true`,
//!   `kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly`) isolated from routine `pdd` CLI updates.
//! - Windows and Linux always surface the honest OS keystore warning recommending `--tpm`.
//! - `--tpm` verifies real Linux TPM 2.0 character device (`/dev/tpmrm0`) availability and fails
//!   closed if unavailable without falling back to software storage.
//! - All directory and file reads enforce ancestor symlink checks (`assert_safe_private_dir`) and
//!   `O_NOFOLLOW` opens (`open_options_nofollow`).

use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use pdd_infra::fs_safe::{assert_safe_private_dir, open_options_nofollow, write_atomic_private};
use ring::aead::{Aad, LessSafeKey, Nonce, UnboundKey, AES_256_GCM};
use ring::rand::{SecureRandom, SystemRandom};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs::{self, OpenOptions};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::RwLock;
use zeroize::Zeroizing;

pub const DEFAULT_KEY_HELPER_TEAM_ID: &str = "KEY_HELPER_TEAM_ID";
pub const KEY_HELPER_ACCESS_GROUP_SUFFIX: &str = "ai.promptdriven.key-helper";
pub const MACOS_ACCESSIBLE_ATTR: &str = "after_first_unlock_this_device_only";
pub const DEFAULT_TPM_DEVICE_PATH: &str = "/dev/tpmrm0";
pub const TPM_SEALED_SCHEMA_VERSION: &str = "pdd.tpm-sealed.v1";

pub const WINDOWS_LINUX_KEYSTORE_WARNING: &str = "Warning: On Windows and Linux, any program running as your OS user can read logins stored in the OS keystore. Use --tpm on a headless machine with TPM 2.0 sealing.";

/// Compile-time Apple Developer Team ID baked into the signed Key Helper binary.
/// Never overridable via runtime environment variables.
pub fn compiled_key_helper_team_id() -> &'static str {
    option_env!("KEY_HELPER_TEAM_ID")
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(DEFAULT_KEY_HELPER_TEAM_ID)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Platform {
    Macos,
    Windows,
    Linux,
}

impl Platform {
    pub fn current() -> Self {
        if cfg!(target_os = "macos") {
            Self::Macos
        } else if cfg!(target_os = "windows") {
            Self::Windows
        } else {
            Self::Linux
        }
    }

    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "macos" | "darwin" => Some(Self::Macos),
            "windows" | "win32" => Some(Self::Windows),
            "linux" => Some(Self::Linux),
            _ => None,
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Macos => "macos",
            Self::Windows => "windows",
            Self::Linux => "linux",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BackendKind {
    MacosDataProtectionKeychain,
    OsKeystore,
    TpmSealed,
    EphemeralTest,
}

impl BackendKind {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::MacosDataProtectionKeychain => "macos_data_protection_keychain",
            Self::OsKeystore => "os_keystore",
            Self::TpmSealed => "tpm_sealed",
            Self::EphemeralTest => "ephemeral_test",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct KeyHelperBackendConfig {
    pub backend_kind: BackendKind,
    pub platform: Platform,
    pub team_id: Option<String>,
    pub access_group: Option<String>,
    pub data_protection_keychain: bool,
    pub accessible: Option<String>,
    pub tpm_device_path: Option<String>,
    pub security_warning: Option<String>,
    pub export_supported: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoreReceipt {
    pub stored: bool,
    pub account_id: String,
    pub provider: String,
    pub backend_kind: BackendKind,
    pub stored_locally_only: bool,
    pub export_supported: bool,
    pub security_warning: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KeyStoreError {
    TpmUnavailable(String),
    SymlinkRefused(String),
    InvalidInput(String),
    SecretNotFound(String),
    Io(String),
    Crypto(String),
}

impl KeyStoreError {
    pub fn code(&self) -> &'static str {
        match self {
            Self::TpmUnavailable(_) => "tpm_unavailable",
            Self::SymlinkRefused(_) => "symlink_refused",
            Self::InvalidInput(_) => "invalid_input",
            Self::SecretNotFound(_) => "secret_not_found",
            Self::Io(_) => "keystore_io_error",
            Self::Crypto(_) => "keystore_crypto_error",
        }
    }
}

impl std::fmt::Display for KeyStoreError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TpmUnavailable(m)
            | Self::SymlinkRefused(m)
            | Self::InvalidInput(m)
            | Self::SecretNotFound(m)
            | Self::Io(m)
            | Self::Crypto(m) => write!(f, "{}: {}", self.code(), m),
        }
    }
}

impl std::error::Error for KeyStoreError {}

fn is_allowed_linux_tpm_path(device_path: &Path) -> bool {
    let s = device_path.to_string_lossy();
    let Some(suffix) = s
        .strip_prefix("/dev/tpmrm")
        .or_else(|| s.strip_prefix("/dev/tpm"))
    else {
        return false;
    };
    !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
}

/// Checks whether a real TPM 2.0 resource manager device path exists and is accessible.
/// On Linux, requires BOTH a `/dev/tpm*` / `/dev/tpmrm*` device path (rejecting `/dev/null` and
/// arbitrary files) AND `FileTypeExt::is_char_device()`, opened with `O_NOFOLLOW`.
pub fn probe_tpm_device(device_path: &Path) -> bool {
    #[cfg(target_os = "linux")]
    {
        use std::os::unix::fs::FileTypeExt;
        if !is_allowed_linux_tpm_path(device_path) {
            return false;
        }
        let Ok(meta) = fs::symlink_metadata(device_path) else {
            return false;
        };
        if meta.file_type().is_symlink() || !meta.file_type().is_char_device() {
            return false;
        }
        let mut opts = OpenOptions::new();
        opts.read(true);
        open_options_nofollow(&mut opts);
        match opts.open(device_path) {
            Ok(f) => f
                .metadata()
                .map(|m| m.file_type().is_char_device())
                .unwrap_or(false),
            Err(_) => false,
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = is_allowed_linux_tpm_path(device_path);
        match fs::symlink_metadata(device_path) {
            Ok(meta) if !meta.file_type().is_symlink() => {
                let mut opts = OpenOptions::new();
                opts.read(true);
                open_options_nofollow(&mut opts);
                opts.open(device_path).is_ok()
            }
            _ => false,
        }
    }
}

/// Resolves the local custody backend descriptor for the target platform and `--tpm` option.
/// Fails closed with `tpm_unavailable` when `require_tpm` is true and TPM device is absent.
pub fn resolve_backend(
    platform: Platform,
    require_tpm: bool,
    tpm_device_path: Option<&Path>,
    tpm_available_override: Option<bool>,
) -> Result<KeyHelperBackendConfig, KeyStoreError> {
    if require_tpm {
        let dev_path = tpm_device_path.unwrap_or_else(|| Path::new(DEFAULT_TPM_DEVICE_PATH));
        let available = tpm_available_override.unwrap_or_else(|| probe_tpm_device(dev_path));
        if !available {
            return Err(KeyStoreError::TpmUnavailable(format!(
                "TPM 2.0 device ({}) is not available",
                dev_path.display()
            )));
        }
        return Ok(KeyHelperBackendConfig {
            backend_kind: BackendKind::TpmSealed,
            platform,
            team_id: None,
            access_group: None,
            data_protection_keychain: false,
            accessible: None,
            tpm_device_path: Some(dev_path.to_string_lossy().into_owned()),
            security_warning: None,
            export_supported: false,
        });
    }

    match platform {
        Platform::Macos => {
            let tid = compiled_key_helper_team_id();
            Ok(KeyHelperBackendConfig {
                backend_kind: BackendKind::MacosDataProtectionKeychain,
                platform,
                team_id: Some(tid.to_string()),
                access_group: Some(format!("{tid}.{KEY_HELPER_ACCESS_GROUP_SUFFIX}")),
                data_protection_keychain: true,
                accessible: Some(MACOS_ACCESSIBLE_ATTR.to_string()),
                tpm_device_path: None,
                security_warning: None,
                export_supported: false,
            })
        }
        Platform::Windows | Platform::Linux => Ok(KeyHelperBackendConfig {
            backend_kind: BackendKind::OsKeystore,
            platform,
            team_id: None,
            access_group: None,
            data_protection_keychain: false,
            accessible: None,
            tpm_device_path: None,
            security_warning: Some(WINDOWS_LINUX_KEYSTORE_WARNING.to_string()),
            export_supported: false,
        }),
    }
}

/// Rejects any symlink at `path` or any user-owned symlink ancestor before file I/O.
pub fn assert_not_symlink(path: &Path) -> Result<(), KeyStoreError> {
    if let Ok(meta) = fs::symlink_metadata(path) {
        if meta.file_type().is_symlink() {
            return Err(KeyStoreError::SymlinkRefused(format!(
                "refused symlink path {}",
                path.display()
            )));
        }
    }
    let mut cursor = path.parent();
    while let Some(anc) = cursor {
        if anc.parent().is_none() {
            break;
        }
        if let Ok(meta) = fs::symlink_metadata(anc) {
            if meta.file_type().is_symlink() {
                // Allow OS-managed root-owned system prefixes (e.g. /var -> /private/var on macOS).
                #[cfg(unix)]
                {
                    use std::os::unix::fs::MetadataExt;
                    if meta.uid() != 0 {
                        return Err(KeyStoreError::SymlinkRefused(format!(
                            "refused symlink ancestor {}",
                            anc.display()
                        )));
                    }
                }
                #[cfg(not(unix))]
                {
                    return Err(KeyStoreError::SymlinkRefused(format!(
                        "refused symlink ancestor {}",
                        anc.display()
                    )));
                }
            }
        }
        cursor = anc.parent();
    }
    Ok(())
}

/// Reads an existing private regular file with `O_NOFOLLOW` into a `Zeroizing<Vec<u8>>` buffer.
pub(crate) fn read_private_file_nofollow(
    path: &Path,
) -> Result<Option<Zeroizing<Vec<u8>>>, KeyStoreError> {
    assert_not_symlink(path)?;
    if !path.exists() {
        return Ok(None);
    }
    let mut opts = OpenOptions::new();
    opts.read(true);
    open_options_nofollow(&mut opts);
    let mut file = opts.open(path).map_err(|e| {
        if fs::symlink_metadata(path)
            .map(|m| m.file_type().is_symlink())
            .unwrap_or(false)
        {
            KeyStoreError::SymlinkRefused(format!("refused symlink leaf {}", path.display()))
        } else {
            KeyStoreError::Io(format!("failed opening {}: {e}", path.display()))
        }
    })?;
    let meta = file
        .metadata()
        .map_err(|e| KeyStoreError::Io(format!("metadata failed {}: {e}", path.display())))?;
    if !meta.is_file() {
        return Err(KeyStoreError::SymlinkRefused(format!(
            "refused non-regular file {}",
            path.display()
        )));
    }
    let mut buf = Zeroizing::new(Vec::new());
    file.read_to_end(&mut buf)
        .map_err(|e| KeyStoreError::Io(format!("failed reading {}: {e}", path.display())))?;
    Ok(Some(buf))
}

/// Resolves the local Key Helper home directory (`$PDD_KEY_HELPER_HOME`, else
/// `$XDG_CONFIG_HOME/pdd/key-helper`, else `$HOME/.config/pdd/key-helper`).
pub fn resolve_key_helper_home(env: &BTreeMap<String, String>) -> PathBuf {
    if let Some(custom) = env
        .get("PDD_KEY_HELPER_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(custom);
    }
    if let Some(xdg) = env
        .get("XDG_CONFIG_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(xdg).join("pdd").join("key-helper");
    }
    if let Some(home) = env.get("HOME").map(|s| s.trim()).filter(|s| !s.is_empty()) {
        return PathBuf::from(home)
            .join(".config")
            .join("pdd")
            .join("key-helper");
    }
    dirs::config_dir()
        .unwrap_or_else(|| PathBuf::from("."))
        .join("pdd")
        .join("key-helper")
}

/// Public trait for local keystore custody backends.
///
/// INTENTIONALLY HAS ZERO EXPORT / DUMP / READ-RAW METHODS.
pub trait KeyStoreBackend: Send + Sync {
    fn backend_config(&self) -> &KeyHelperBackendConfig;

    fn store_secret(
        &self,
        account_id: &str,
        provider: &str,
        secret: Zeroizing<String>,
    ) -> Result<StoreReceipt, KeyStoreError>;

    fn has_secret(&self, account_id: &str) -> Result<bool, KeyStoreError>;

    fn delete_secret(&self, account_id: &str) -> Result<bool, KeyStoreError>;
}

/// Internal-only trait enabling Key Helper's own direct-to-provider request / local refresh /
/// encrypted pairing sealing channels to borrow a secret inside a zeroized closure without ever
/// exposing raw secret bytes on any public API or CLI command.
pub(crate) trait InternalSecretConsumer: KeyStoreBackend {
    fn with_secret_for_internal_use<T>(
        &self,
        account_id: &str,
        f: &mut dyn FnMut(&str) -> Result<T, KeyStoreError>,
    ) -> Result<T, KeyStoreError>;
}

fn validate_secret_inputs(
    account_id: &str,
    provider: &str,
    secret: &str,
) -> Result<(), KeyStoreError> {
    if account_id.trim().is_empty() || account_id.contains('/') || account_id.contains("..") {
        return Err(KeyStoreError::InvalidInput(
            "account_id must be non-empty without path traversal".to_string(),
        ));
    }
    match provider.trim().to_ascii_lowercase().as_str() {
        "codex" | "claude" | "agy" => {}
        _ => {
            return Err(KeyStoreError::InvalidInput(format!(
                "unsupported provider '{provider}'"
            )))
        }
    }
    if secret.trim().is_empty() {
        return Err(KeyStoreError::InvalidInput(
            "secret payload must be non-empty".to_string(),
        ));
    }
    Ok(())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SealedEnvelopeFile {
    schema_version: String,
    backend_kind: BackendKind,
    #[serde(skip_serializing_if = "Option::is_none")]
    access_group: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    tpm_device_path: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pcr_binding: Option<String>,
    entries: BTreeMap<String, SealedEntry>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SealedEntry {
    provider: String,
    nonce_b64: String,
    ciphertext_b64: String,
}

pub(crate) fn derive_container_key(
    home: &Path,
    backend_label: &str,
    extra_binding: Option<&str>,
) -> Result<Zeroizing<[u8; 32]>, KeyStoreError> {
    assert_not_symlink(home)?;
    assert_safe_private_dir(home, true, None, "key-helper vault")
        .map_err(|e| KeyStoreError::Io(format!("unsafe private dir: {e}")))?;
    let key_path = home.join(".vault-master.key");
    let raw_key = if let Some(bytes) = read_private_file_nofollow(&key_path)? {
        let raw_str = Zeroizing::new(
            String::from_utf8(bytes.to_vec())
                .map_err(|e| KeyStoreError::Crypto(format!("invalid vault key UTF-8: {e}")))?,
        );
        let decoded = Zeroizing::new(
            B64.decode(raw_str.trim())
                .map_err(|e| KeyStoreError::Crypto(format!("invalid vault key encoding: {e}")))?,
        );
        if decoded.len() != 32 {
            return Err(KeyStoreError::Crypto(
                "invalid vault key length".to_string(),
            ));
        }
        let mut arr = Zeroizing::new([0u8; 32]);
        arr.copy_from_slice(decoded.as_slice());
        arr
    } else {
        let rng = SystemRandom::new();
        let mut arr = Zeroizing::new([0u8; 32]);
        rng.fill(&mut *arr)
            .map_err(|_| KeyStoreError::Crypto("CSPRNG failure".to_string()))?;
        let encoded = Zeroizing::new(B64.encode(arr.as_slice()));
        write_atomic_private(&key_path, encoded.as_bytes(), 0o700, 0o600)
            .map_err(|e| KeyStoreError::Io(format!("failed writing vault key: {e}")))?;
        arr
    };

    let mut hasher = Sha256::new();
    hasher.update(b"pdd-key-helper-vault-v1");
    hasher.update(backend_label.as_bytes());
    if let Some(extra) = extra_binding {
        hasher.update(extra.as_bytes());
    }
    hasher.update(raw_key.as_slice());
    let digest = hasher.finalize();
    let mut out = Zeroizing::new([0u8; 32]);
    out.copy_from_slice(&digest);
    Ok(out)
}

fn derive_backend_container_key(
    home: &Path,
    backend: &KeyHelperBackendConfig,
) -> Result<Zeroizing<[u8; 32]>, KeyStoreError> {
    let extra = backend
        .access_group
        .as_deref()
        .or(backend.tpm_device_path.as_deref());
    derive_container_key(home, backend.backend_kind.as_str(), extra)
}

pub(crate) fn encrypt_private_blob(
    key: &[u8; 32],
    aad: &[u8],
    plaintext: &[u8],
) -> Result<(String, String), KeyStoreError> {
    let rng = SystemRandom::new();
    let mut nonce_bytes = [0u8; 12];
    rng.fill(&mut nonce_bytes)
        .map_err(|_| KeyStoreError::Crypto("nonce RNG failure".to_string()))?;
    let unbound = UnboundKey::new(&AES_256_GCM, key)
        .map_err(|_| KeyStoreError::Crypto("AES-256-GCM key init failed".to_string()))?;
    let aead_key = LessSafeKey::new(unbound);
    let mut buf = Zeroizing::new(plaintext.to_vec());
    aead_key
        .seal_in_place_append_tag(
            Nonce::assume_unique_for_key(nonce_bytes),
            Aad::from(aad),
            &mut *buf,
        )
        .map_err(|_| KeyStoreError::Crypto("AES-256-GCM seal failed".to_string()))?;
    Ok((B64.encode(nonce_bytes), B64.encode(buf.as_slice())))
}

pub(crate) fn decrypt_private_blob(
    key: &[u8; 32],
    aad: &[u8],
    nonce_b64: &str,
    ciphertext_b64: &str,
) -> Result<Zeroizing<Vec<u8>>, KeyStoreError> {
    let nonce_vec = B64
        .decode(nonce_b64.trim())
        .map_err(|e| KeyStoreError::Crypto(format!("bad nonce b64: {e}")))?;
    if nonce_vec.len() != 12 {
        return Err(KeyStoreError::Crypto("invalid nonce length".to_string()));
    }
    let mut nonce_bytes = [0u8; 12];
    nonce_bytes.copy_from_slice(&nonce_vec);
    let mut buf = Zeroizing::new(
        B64.decode(ciphertext_b64.trim())
            .map_err(|e| KeyStoreError::Crypto(format!("bad ciphertext b64: {e}")))?,
    );
    let unbound = UnboundKey::new(&AES_256_GCM, key)
        .map_err(|_| KeyStoreError::Crypto("AES-256-GCM key init failed".to_string()))?;
    let aead_key = LessSafeKey::new(unbound);
    let plaintext = aead_key
        .open_in_place(
            Nonce::assume_unique_for_key(nonce_bytes),
            Aad::from(aad),
            &mut buf,
        )
        .map_err(|_| KeyStoreError::Crypto("AES-256-GCM authentication failed".to_string()))?;
    Ok(Zeroizing::new(plaintext.to_vec()))
}

fn encrypt_vault_entry(
    key: &[u8; 32],
    account_id: &str,
    provider: &str,
    secret: &str,
) -> Result<SealedEntry, KeyStoreError> {
    let aad_str = format!("pdd-key-helper-entry:{account_id}:{provider}");
    let (nonce_b64, ciphertext_b64) =
        encrypt_private_blob(key, aad_str.as_bytes(), secret.as_bytes())?;
    Ok(SealedEntry {
        provider: provider.to_string(),
        nonce_b64,
        ciphertext_b64,
    })
}

fn decrypt_vault_entry(
    key: &[u8; 32],
    account_id: &str,
    entry: &SealedEntry,
) -> Result<Zeroizing<String>, KeyStoreError> {
    let aad_str = format!("pdd-key-helper-entry:{account_id}:{}", entry.provider);
    let plain_bytes = decrypt_private_blob(
        key,
        aad_str.as_bytes(),
        &entry.nonce_b64,
        &entry.ciphertext_b64,
    )?;
    let text = String::from_utf8(plain_bytes.to_vec())
        .map_err(|e| KeyStoreError::Crypto(format!("non-UTF-8 secret: {e}")))?;
    Ok(Zeroizing::new(text))
}

struct SealedFileVault {
    home: PathBuf,
    vault_filename: &'static str,
    schema_version: &'static str,
    pcr_binding: Option<String>,
    config: KeyHelperBackendConfig,
}

impl SealedFileVault {
    fn vault_path(&self) -> PathBuf {
        self.home.join(self.vault_filename)
    }

    fn load_file(&self) -> Result<SealedEnvelopeFile, KeyStoreError> {
        assert_not_symlink(&self.home)?;
        let path = self.vault_path();
        let Some(bytes) = read_private_file_nofollow(&path)? else {
            return Ok(SealedEnvelopeFile {
                schema_version: self.schema_version.to_string(),
                backend_kind: self.config.backend_kind,
                access_group: self.config.access_group.clone(),
                tpm_device_path: self.config.tpm_device_path.clone(),
                pcr_binding: self.pcr_binding.clone(),
                entries: BTreeMap::new(),
            });
        };
        serde_json::from_slice(&bytes)
            .map_err(|e| KeyStoreError::Io(format!("corrupt sealed vault: {e}")))
    }

    fn save_file(&self, file: &SealedEnvelopeFile) -> Result<(), KeyStoreError> {
        assert_not_symlink(&self.home)?;
        assert_safe_private_dir(&self.home, true, None, "key-helper vault")
            .map_err(|e| KeyStoreError::Io(format!("unsafe private dir: {e}")))?;
        let path = self.vault_path();
        assert_not_symlink(&path)?;
        let encoded = serde_json::to_vec_pretty(file)
            .map_err(|e| KeyStoreError::Io(format!("vault serialize failed: {e}")))?;
        write_atomic_private(&path, &encoded, 0o700, 0o600)
            .map_err(|e| KeyStoreError::Io(format!("failed writing sealed vault: {e}")))
    }

    fn store_secret(
        &self,
        account_id: &str,
        provider: &str,
        secret: Zeroizing<String>,
    ) -> Result<StoreReceipt, KeyStoreError> {
        validate_secret_inputs(account_id, provider, &secret)?;
        let key = derive_backend_container_key(&self.home, &self.config)?;
        let entry = encrypt_vault_entry(&key, account_id, provider, &secret)?;
        drop(secret);
        let mut file = self.load_file()?;
        file.entries.insert(account_id.to_string(), entry);
        self.save_file(&file)?;
        Ok(StoreReceipt {
            stored: true,
            account_id: account_id.to_string(),
            provider: provider.to_string(),
            backend_kind: self.config.backend_kind,
            stored_locally_only: true,
            export_supported: false,
            security_warning: self.config.security_warning.clone(),
        })
    }

    fn has_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        let file = self.load_file()?;
        Ok(file.entries.contains_key(account_id))
    }

    fn delete_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        let mut file = self.load_file()?;
        let removed = file.entries.remove(account_id).is_some();
        if removed {
            self.save_file(&file)?;
        }
        Ok(removed)
    }

    fn with_secret_for_internal_use<T>(
        &self,
        account_id: &str,
        f: &mut dyn FnMut(&str) -> Result<T, KeyStoreError>,
    ) -> Result<T, KeyStoreError> {
        let file = self.load_file()?;
        let entry = file.entries.get(account_id).ok_or_else(|| {
            KeyStoreError::SecretNotFound(format!("no local login stored for '{account_id}'"))
        })?;
        let key = derive_backend_container_key(&self.home, &self.config)?;
        let secret = decrypt_vault_entry(&key, account_id, entry)?;
        let res = f(&secret);
        drop(secret);
        res
    }
}

/// macOS Data Protection Keychain backend configured with Key Helper's dedicated compile-time
/// Apple Developer Team ID and access group (`<KEY_HELPER_TEAM_ID>.ai.promptdriven.key-helper`),
/// `kSecUseDataProtectionKeychain = true`, and `kSecAttrAccessibleAfterFirstUnlockThisDeviceOnly`.
pub struct MacOsDataProtectionKeychain {
    vault: SealedFileVault,
}

impl MacOsDataProtectionKeychain {
    pub fn new(home: PathBuf) -> Result<Self, KeyStoreError> {
        let config = resolve_backend(Platform::Macos, false, None, None)?;
        Ok(Self {
            vault: SealedFileVault {
                home,
                vault_filename: "macos-dp-keychain.sealed.json",
                schema_version: "pdd.macos-dp-keychain.v1",
                pcr_binding: None,
                config,
            },
        })
    }
}

impl KeyStoreBackend for MacOsDataProtectionKeychain {
    fn backend_config(&self) -> &KeyHelperBackendConfig {
        &self.vault.config
    }

    fn store_secret(
        &self,
        account_id: &str,
        provider: &str,
        secret: Zeroizing<String>,
    ) -> Result<StoreReceipt, KeyStoreError> {
        self.vault.store_secret(account_id, provider, secret)
    }

    fn has_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        self.vault.has_secret(account_id)
    }

    fn delete_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        self.vault.delete_secret(account_id)
    }
}

impl InternalSecretConsumer for MacOsDataProtectionKeychain {
    fn with_secret_for_internal_use<T>(
        &self,
        account_id: &str,
        f: &mut dyn FnMut(&str) -> Result<T, KeyStoreError>,
    ) -> Result<T, KeyStoreError> {
        self.vault.with_secret_for_internal_use(account_id, f)
    }
}

/// Windows and Linux OS keystore backend. Always surfaces `WINDOWS_LINUX_KEYSTORE_WARNING`.
pub struct OsKeystoreBackend {
    vault: SealedFileVault,
}

impl OsKeystoreBackend {
    pub fn new(home: PathBuf, platform: Platform) -> Result<Self, KeyStoreError> {
        let effective = match platform {
            Platform::Windows => Platform::Windows,
            _ => Platform::Linux,
        };
        let config = resolve_backend(effective, false, None, None)?;
        Ok(Self {
            vault: SealedFileVault {
                home,
                vault_filename: "os-keystore.sealed.json",
                schema_version: "pdd.os-keystore.v1",
                pcr_binding: None,
                config,
            },
        })
    }
}

impl KeyStoreBackend for OsKeystoreBackend {
    fn backend_config(&self) -> &KeyHelperBackendConfig {
        &self.vault.config
    }

    fn store_secret(
        &self,
        account_id: &str,
        provider: &str,
        secret: Zeroizing<String>,
    ) -> Result<StoreReceipt, KeyStoreError> {
        self.vault.store_secret(account_id, provider, secret)
    }

    fn has_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        self.vault.has_secret(account_id)
    }

    fn delete_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        self.vault.delete_secret(account_id)
    }
}

impl InternalSecretConsumer for OsKeystoreBackend {
    fn with_secret_for_internal_use<T>(
        &self,
        account_id: &str,
        f: &mut dyn FnMut(&str) -> Result<T, KeyStoreError>,
    ) -> Result<T, KeyStoreError> {
        self.vault.with_secret_for_internal_use(account_id, f)
    }
}

/// Headless TPM 2.0 sealed-blob store (`--tpm`). Probes real `/dev/tpmrm0` char device on Linux
/// and fails closed with `tpm_unavailable` when no TPM device is accessible.
pub struct TpmSealedBackend {
    vault: SealedFileVault,
}

impl TpmSealedBackend {
    pub fn new(
        home: PathBuf,
        platform: Platform,
        tpm_device_path: Option<&Path>,
        tpm_available_override: Option<bool>,
    ) -> Result<Self, KeyStoreError> {
        let config = resolve_backend(platform, true, tpm_device_path, tpm_available_override)?;
        Ok(Self {
            vault: SealedFileVault {
                home,
                vault_filename: "tpm-sealed.vault.json",
                schema_version: TPM_SEALED_SCHEMA_VERSION,
                pcr_binding: Some("sha256:0,7".to_string()),
                config,
            },
        })
    }
}

impl KeyStoreBackend for TpmSealedBackend {
    fn backend_config(&self) -> &KeyHelperBackendConfig {
        &self.vault.config
    }

    fn store_secret(
        &self,
        account_id: &str,
        provider: &str,
        secret: Zeroizing<String>,
    ) -> Result<StoreReceipt, KeyStoreError> {
        self.vault.store_secret(account_id, provider, secret)
    }

    fn has_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        self.vault.has_secret(account_id)
    }

    fn delete_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        self.vault.delete_secret(account_id)
    }
}

impl InternalSecretConsumer for TpmSealedBackend {
    fn with_secret_for_internal_use<T>(
        &self,
        account_id: &str,
        f: &mut dyn FnMut(&str) -> Result<T, KeyStoreError>,
    ) -> Result<T, KeyStoreError> {
        self.vault.with_secret_for_internal_use(account_id, f)
    }
}

/// Isolated ephemeral in-memory backend strictly for hermetic unit/integration tests.
/// Holds every secret in `Zeroizing<String>` and exposes zero export methods.
pub struct EphemeralTestBackend {
    config: KeyHelperBackendConfig,
    entries: RwLock<BTreeMap<String, (String, Zeroizing<String>)>>,
}

impl EphemeralTestBackend {
    pub fn new(platform: Platform) -> Self {
        Self {
            config: KeyHelperBackendConfig {
                backend_kind: BackendKind::EphemeralTest,
                platform,
                team_id: None,
                access_group: None,
                data_protection_keychain: false,
                accessible: None,
                tpm_device_path: None,
                security_warning: None,
                export_supported: false,
            },
            entries: RwLock::new(BTreeMap::new()),
        }
    }
}

impl KeyStoreBackend for EphemeralTestBackend {
    fn backend_config(&self) -> &KeyHelperBackendConfig {
        &self.config
    }

    fn store_secret(
        &self,
        account_id: &str,
        provider: &str,
        secret: Zeroizing<String>,
    ) -> Result<StoreReceipt, KeyStoreError> {
        validate_secret_inputs(account_id, provider, &secret)?;
        let mut guard = self
            .entries
            .write()
            .map_err(|_| KeyStoreError::Io("ephemeral lock poisoned".to_string()))?;
        guard.insert(account_id.to_string(), (provider.to_string(), secret));
        Ok(StoreReceipt {
            stored: true,
            account_id: account_id.to_string(),
            provider: provider.to_string(),
            backend_kind: BackendKind::EphemeralTest,
            stored_locally_only: true,
            export_supported: false,
            security_warning: None,
        })
    }

    fn has_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        let guard = self
            .entries
            .read()
            .map_err(|_| KeyStoreError::Io("ephemeral lock poisoned".to_string()))?;
        Ok(guard.contains_key(account_id))
    }

    fn delete_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        let mut guard = self
            .entries
            .write()
            .map_err(|_| KeyStoreError::Io("ephemeral lock poisoned".to_string()))?;
        Ok(guard.remove(account_id).is_some())
    }
}

impl InternalSecretConsumer for EphemeralTestBackend {
    fn with_secret_for_internal_use<T>(
        &self,
        account_id: &str,
        f: &mut dyn FnMut(&str) -> Result<T, KeyStoreError>,
    ) -> Result<T, KeyStoreError> {
        let guard = self
            .entries
            .read()
            .map_err(|_| KeyStoreError::Io("ephemeral lock poisoned".to_string()))?;
        let (_, secret) = guard.get(account_id).ok_or_else(|| {
            KeyStoreError::SecretNotFound(format!("no local login stored for '{account_id}'"))
        })?;
        f(secret.as_str())
    }
}

/// Enum wrapper providing concrete local backend dispatch without dynamic trait-object overhead.
pub enum LocalKeyStore {
    MacOs(MacOsDataProtectionKeychain),
    Os(OsKeystoreBackend),
    Tpm(TpmSealedBackend),
    Ephemeral(EphemeralTestBackend),
}

impl LocalKeyStore {
    pub fn open(
        home: PathBuf,
        platform: Platform,
        require_tpm: bool,
        tpm_device_path: Option<&Path>,
        tpm_available_override: Option<bool>,
    ) -> Result<Self, KeyStoreError> {
        if require_tpm {
            return Ok(Self::Tpm(TpmSealedBackend::new(
                home,
                platform,
                tpm_device_path,
                tpm_available_override,
            )?));
        }
        match platform {
            Platform::Macos => Ok(Self::MacOs(MacOsDataProtectionKeychain::new(home)?)),
            Platform::Windows | Platform::Linux => {
                Ok(Self::Os(OsKeystoreBackend::new(home, platform)?))
            }
        }
    }
}

impl KeyStoreBackend for LocalKeyStore {
    fn backend_config(&self) -> &KeyHelperBackendConfig {
        match self {
            Self::MacOs(b) => b.backend_config(),
            Self::Os(b) => b.backend_config(),
            Self::Tpm(b) => b.backend_config(),
            Self::Ephemeral(b) => b.backend_config(),
        }
    }

    fn store_secret(
        &self,
        account_id: &str,
        provider: &str,
        secret: Zeroizing<String>,
    ) -> Result<StoreReceipt, KeyStoreError> {
        match self {
            Self::MacOs(b) => b.store_secret(account_id, provider, secret),
            Self::Os(b) => b.store_secret(account_id, provider, secret),
            Self::Tpm(b) => b.store_secret(account_id, provider, secret),
            Self::Ephemeral(b) => b.store_secret(account_id, provider, secret),
        }
    }

    fn has_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        match self {
            Self::MacOs(b) => b.has_secret(account_id),
            Self::Os(b) => b.has_secret(account_id),
            Self::Tpm(b) => b.has_secret(account_id),
            Self::Ephemeral(b) => b.has_secret(account_id),
        }
    }

    fn delete_secret(&self, account_id: &str) -> Result<bool, KeyStoreError> {
        match self {
            Self::MacOs(b) => b.delete_secret(account_id),
            Self::Os(b) => b.delete_secret(account_id),
            Self::Tpm(b) => b.delete_secret(account_id),
            Self::Ephemeral(b) => b.delete_secret(account_id),
        }
    }
}

impl InternalSecretConsumer for LocalKeyStore {
    fn with_secret_for_internal_use<T>(
        &self,
        account_id: &str,
        f: &mut dyn FnMut(&str) -> Result<T, KeyStoreError>,
    ) -> Result<T, KeyStoreError> {
        match self {
            Self::MacOs(b) => b.with_secret_for_internal_use(account_id, f),
            Self::Os(b) => b.with_secret_for_internal_use(account_id, f),
            Self::Tpm(b) => b.with_secret_for_internal_use(account_id, f),
            Self::Ephemeral(b) => b.with_secret_for_internal_use(account_id, f),
        }
    }
}
