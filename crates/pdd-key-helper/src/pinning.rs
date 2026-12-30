// Prompt: prompts/cli/build-pinning.prompt.md

//! Day-1 Personal Build Pinning and Fresh AWS Nitro Attestation Verification.
//!
//! Core guarantees:
//! - SILENCE NEVER APPROVES A NEW BUILD: if no build hash is pinned locally for the target
//!   component (`gateway` or `key_helper`), attestation verification unconditionally refuses with
//!   `build_not_pinned`.
//! - Fresh AWS Nitro attestation verification enforces:
//!   1. Valid component (`gateway` | `key_helper`).
//!   2. Valid attestation document signature (verified cryptographically or explicitly provided).
//!   3. Non-blank single-use `challenge_nonce == attested_nonce`.
//!   4. Timestamp freshness (`attested_timestamp_s > 0` and `|now_s - attested_timestamp_s| <= 300s`).
//!   5. Node receiving key match (`attested_node_pubkey_hex == target_node_pubkey_hex`, 64-char hex).
//!   6. Pinned build exists (`build_not_pinned` otherwise).
//!   7. Attested `pcr0_hash` strictly equals locally pinned `build_hash` (`build_hash_mismatch`).
//!   8. Optional team policy (`require-attestation <reviewer_pubkey_hex>`): valid Ed25519
//!      signature over `"<component>:<pcr0_hash>"` from a configured reviewer key.
//!   9. `+48h HOLD` gate hook (`active_hold_or_missing_log` blocks switching to a new build).
//! - Policy file is written atomically with Unix mode `0600` under `0700` parent directory and
//!   refuses symlinks.

use crate::pairing::verify_ed25519_hex;
use crate::store::{assert_not_symlink, read_private_file_nofollow};
use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use pdd_infra::fs_safe::{assert_safe_private_dir, write_atomic_private};
use ring::signature::{Ed25519KeyPair, KeyPair, UnparsedPublicKey, ED25519};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

pub const BUILD_PINNING_SCHEMA_VERSION: &str = "pdd.build-pinning.v1";
pub const MAX_ATTESTATION_SKEW_SECONDS: i64 = 300;
pub const COSE_SIGN1_CONTEXT: &str = "Signature1";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Component {
    Gateway,
    KeyHelper,
}

impl Component {
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "gateway" => Some(Self::Gateway),
            "key_helper" | "key-helper" => Some(Self::KeyHelper),
            _ => None,
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Gateway => "gateway",
            Self::KeyHelper => "key_helper",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PinnedBuild {
    pub build_hash: String,
    pub hash_alg: String,
    pub pinned_at: String,
    pub note: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BuildPinPolicy {
    pub schema_version: String,
    pub pinned_builds: BTreeMap<String, PinnedBuild>,
    pub required_reviewer_pubkeys: Vec<String>,
    pub enforce_hold_gate: bool,
    pub updated_at: Option<String>,
}

impl Default for BuildPinPolicy {
    fn default() -> Self {
        Self {
            schema_version: BUILD_PINNING_SCHEMA_VERSION.to_string(),
            pinned_builds: BTreeMap::new(),
            required_reviewer_pubkeys: Vec::new(),
            enforce_hold_gate: true,
            updated_at: None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HoldState {
    Clear,
    ActiveHold,
    MissingLog,
}

impl HoldState {
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "clear" => Some(Self::Clear),
            "active_hold" => Some(Self::ActiveHold),
            "missing_log" => Some(Self::MissingLog),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AttestationDecision {
    Approved,
    Refused,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NitroAttestationInput {
    pub component: String,
    pub challenge_nonce: String,
    pub attested_nonce: String,
    pub attested_timestamp_s: i64,
    pub now_s: i64,
    pub pcr0_hash: String,
    pub attested_node_pubkey_hex: String,
    pub target_node_pubkey_hex: String,
    pub document_signature_valid: bool,
    pub reviewer_pubkey_hex: Option<String>,
    pub reviewer_signature_hex: Option<String>,
    pub hold_state: Option<HoldState>,
    pub switching_to_new_build: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NitroAttestationCheck {
    pub component: String,
    pub pcr0_hash: String,
    pub pinned_build_hash: Option<String>,
    pub decision: AttestationDecision,
    pub approved: bool,
    pub error_code: Option<String>,
    pub reason: String,
}

/// Structured signed Nitro attestation document (COSE_Sign1-shaped envelope carrying canonical
/// attestation payload bytes + Ed25519 signature over `["Signature1", protected, "", payload]`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct NitroAttestationPayload {
    pub module_id: String,
    pub timestamp_s: i64,
    pub digest: String,
    pub pcrs: BTreeMap<u8, String>,
    pub public_key_hex: String,
    pub nonce: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignedNitroAttestationDocument {
    pub protected_header_b64: String,
    pub payload_b64: String,
    pub signature_b64: String,
}

impl SignedNitroAttestationDocument {
    /// Signs a canonical Nitro attestation payload using an Ed25519 keypair (COSE_Sign1 framing).
    pub fn sign_for_test_or_enclave(
        payload: &NitroAttestationPayload,
        signer_seed: &[u8; 32],
    ) -> Result<Self, PinningError> {
        let protected = br#"{"alg":"EdDSA","typ":"nitro-attestation-v1"}"#;
        let payload_bytes = serde_json::to_vec(payload)
            .map_err(|e| PinningError::Io(format!("serialize attestation payload failed: {e}")))?;
        let sig_structure = cose_sign1_sig_structure(protected, &payload_bytes);
        let kp = Ed25519KeyPair::from_seed_unchecked(signer_seed)
            .map_err(|_| PinningError::Io("invalid Ed25519 signer seed".into()))?;
        let sig = kp.sign(&sig_structure);
        Ok(Self {
            protected_header_b64: B64.encode(protected),
            payload_b64: B64.encode(payload_bytes),
            signature_b64: B64.encode(sig.as_ref()),
        })
    }

    /// Parses and cryptographically verifies the COSE_Sign1 document signature against
    /// `attestation_root_pubkey_hex`.
    pub fn parse_and_verify_signature(
        &self,
        attestation_root_pubkey_hex: &str,
    ) -> Result<(NitroAttestationPayload, bool), PinningError> {
        let protected = B64
            .decode(self.protected_header_b64.trim())
            .map_err(|e| PinningError::InvalidInput(format!("bad protected_header_b64: {e}")))?;
        let payload_bytes = B64
            .decode(self.payload_b64.trim())
            .map_err(|e| PinningError::InvalidInput(format!("bad payload_b64: {e}")))?;
        let sig_bytes = B64
            .decode(self.signature_b64.trim())
            .map_err(|e| PinningError::InvalidInput(format!("bad signature_b64: {e}")))?;
        let payload: NitroAttestationPayload =
            serde_json::from_slice(&payload_bytes).map_err(|e| {
                PinningError::InvalidInput(format!("bad attestation payload JSON: {e}"))
            })?;

        let root_pk = hex::decode(attestation_root_pubkey_hex.trim()).map_err(|_| {
            PinningError::InvalidInput("invalid attestation root pubkey hex".into())
        })?;
        let sig_structure = cose_sign1_sig_structure(&protected, &payload_bytes);
        let sig_valid = root_pk.len() == 32
            && sig_bytes.len() == 64
            && UnparsedPublicKey::new(&ED25519, &root_pk)
                .verify(&sig_structure, &sig_bytes)
                .is_ok();
        Ok((payload, sig_valid))
    }
}

fn cose_sign1_sig_structure(protected: &[u8], payload: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(32 + protected.len() + payload.len());
    out.extend_from_slice(COSE_SIGN1_CONTEXT.as_bytes());
    out.extend_from_slice(&(protected.len() as u32).to_be_bytes());
    out.extend_from_slice(protected);
    out.extend_from_slice(&0u32.to_be_bytes()); // empty external_aad
    out.extend_from_slice(&(payload.len() as u32).to_be_bytes());
    out.extend_from_slice(payload);
    out
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PinningError {
    InvalidComponent(String),
    InvalidBuildHash(String),
    InvalidReviewerKey(String),
    ReviewerAttestationMissing(String),
    ReviewerAttestationInvalid(String),
    InvalidInput(String),
    SymlinkRefused(String),
    Io(String),
}

impl PinningError {
    pub fn code(&self) -> &'static str {
        match self {
            Self::InvalidComponent(_) => "invalid_component",
            Self::InvalidBuildHash(_) => "invalid_build_hash",
            Self::InvalidReviewerKey(_) => "invalid_reviewer_key",
            Self::ReviewerAttestationMissing(_) => "reviewer_attestation_missing",
            Self::ReviewerAttestationInvalid(_) => "reviewer_attestation_invalid",
            Self::InvalidInput(_) => "invalid_input",
            Self::SymlinkRefused(_) => "symlink_refused",
            Self::Io(_) => "pin_store_io_error",
        }
    }
}

impl std::fmt::Display for PinningError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidComponent(m)
            | Self::InvalidBuildHash(m)
            | Self::InvalidReviewerKey(m)
            | Self::ReviewerAttestationMissing(m)
            | Self::ReviewerAttestationInvalid(m)
            | Self::InvalidInput(m)
            | Self::SymlinkRefused(m)
            | Self::Io(m) => write!(f, "{}: {}", self.code(), m),
        }
    }
}

impl std::error::Error for PinningError {}

pub fn is_valid_hex_of_len(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

pub fn normalize_build_hash(raw: &str) -> Result<(String, &'static str), PinningError> {
    let clean = raw.trim().to_ascii_lowercase();
    if is_valid_hex_of_len(&clean, 64) {
        Ok((clean, "sha256"))
    } else if is_valid_hex_of_len(&clean, 96) {
        Ok((clean, "sha384"))
    } else {
        Err(PinningError::InvalidBuildHash(
            "build_hash must be 64-char SHA-256 or 96-char SHA-384 hex".into(),
        ))
    }
}

pub fn normalize_ed25519_pubkey_hex(raw: &str) -> Result<String, PinningError> {
    let clean = raw.trim().to_ascii_lowercase();
    if is_valid_hex_of_len(&clean, 64) {
        Ok(clean)
    } else {
        Err(PinningError::InvalidReviewerKey(
            "reviewer_pubkey_hex must be 64-char lowercase hex (32-byte Ed25519 key)".into(),
        ))
    }
}

/// Resolves the local build-pinning policy path:
/// `$PDD_KEY_HELPER_HOME/build-pinning.json`, else `$XDG_CONFIG_HOME/pdd/build-pinning.json`,
/// else `$HOME/.config/pdd/build-pinning.json`.
pub fn resolve_build_pinning_path(env: &BTreeMap<String, String>) -> PathBuf {
    if let Some(kh) = env
        .get("PDD_KEY_HELPER_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(kh).join("build-pinning.json");
    }
    if let Some(xdg) = env
        .get("XDG_CONFIG_HOME")
        .map(|s| s.trim())
        .filter(|s| !s.is_empty())
    {
        return PathBuf::from(xdg).join("pdd").join("build-pinning.json");
    }
    if let Some(home) = env.get("HOME").map(|s| s.trim()).filter(|s| !s.is_empty()) {
        return PathBuf::from(home)
            .join(".config")
            .join("pdd")
            .join("build-pinning.json");
    }
    dirs::config_dir()
        .unwrap_or_else(|| PathBuf::from("."))
        .join("pdd")
        .join("build-pinning.json")
}

/// Atomic `0600` local store for `BuildPinPolicy`.
pub struct BuildPinStore {
    path: PathBuf,
}

impl BuildPinStore {
    pub fn new(path: PathBuf) -> Self {
        Self { path }
    }

    pub fn from_env(env: &BTreeMap<String, String>) -> Self {
        Self::new(resolve_build_pinning_path(env))
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn load(&self) -> Result<BuildPinPolicy, PinningError> {
        let Some(bytes) = read_private_file_nofollow(&self.path)
            .map_err(|e| PinningError::SymlinkRefused(e.to_string()))?
        else {
            return Ok(BuildPinPolicy::default());
        };
        serde_json::from_slice(&bytes)
            .map_err(|e| PinningError::Io(format!("parse build-pinning policy failed: {e}")))
    }

    pub fn save(&self, policy: &BuildPinPolicy) -> Result<(), PinningError> {
        if let Some(parent) = self.path.parent() {
            assert_not_symlink(parent).map_err(|e| PinningError::SymlinkRefused(e.to_string()))?;
            assert_safe_private_dir(parent, true, None, "key-helper build pinning")
                .map_err(|e| PinningError::Io(format!("unsafe private dir: {e}")))?;
        }
        assert_not_symlink(&self.path).map_err(|e| PinningError::SymlinkRefused(e.to_string()))?;
        let data = serde_json::to_vec_pretty(policy)
            .map_err(|e| PinningError::Io(format!("serialize build-pinning policy failed: {e}")))?;
        write_atomic_private(&self.path, &data, 0o700, 0o600)
            .map_err(|e| PinningError::Io(format!("write build-pinning policy failed: {e}")))
    }
}

/// Helper to generate an Ed25519 reviewer signature over `"<component>:<build_hash>"` (hex).
pub fn sign_build_review_hex(
    reviewer_seed: &[u8; 32],
    component: Component,
    build_hash: &str,
) -> Result<(String, String), PinningError> {
    let (norm_hash, _) = normalize_build_hash(build_hash)?;
    let kp = Ed25519KeyPair::from_seed_unchecked(reviewer_seed)
        .map_err(|_| PinningError::Io("invalid Ed25519 reviewer seed".into()))?;
    let msg = format!("{}:{norm_hash}", component.as_str());
    let sig = kp.sign(msg.as_bytes());
    Ok((
        hex::encode(kp.public_key().as_ref()),
        hex::encode(sig.as_ref()),
    ))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PinBuildReceipt {
    pub component: String,
    pub pinned_build: PinnedBuild,
    pub policy: BuildPinPolicy,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RequireAttestationReceipt {
    pub added: bool,
    pub reviewer_pubkey_hex: String,
    pub required_reviewer_pubkeys: Vec<String>,
}

/// Pins an explicitly approved build hash in local `BuildPinPolicy`.
/// If `required_reviewer_pubkeys` is non-empty, requires a verified Ed25519 signature over
/// `"<component>:<build_hash>"` from a configured reviewer key before persisting.
pub fn pin_build(
    store: &BuildPinStore,
    component_raw: Option<&str>,
    build_hash_raw: &str,
    note: Option<&str>,
    reviewer_pubkey_hex: Option<&str>,
    reviewer_signature_hex: Option<&str>,
    now_iso: &str,
) -> Result<PinBuildReceipt, PinningError> {
    let component_str = component_raw.unwrap_or("gateway");
    let component = Component::parse(component_str).ok_or_else(|| {
        PinningError::InvalidComponent(format!(
            "unsupported component '{component_str}'; expected 'gateway' or 'key_helper'"
        ))
    })?;
    let (build_hash, hash_alg) = normalize_build_hash(build_hash_raw)?;

    let mut policy = store.load()?;
    if !policy.required_reviewer_pubkeys.is_empty() {
        verify_team_reviewer_signature(
            &policy.required_reviewer_pubkeys,
            component,
            &build_hash,
            reviewer_pubkey_hex,
            reviewer_signature_hex,
        )?;
    }

    let pinned_build = PinnedBuild {
        build_hash,
        hash_alg: hash_alg.to_string(),
        pinned_at: now_iso.to_string(),
        note: note
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string),
    };
    policy
        .pinned_builds
        .insert(component.as_str().to_string(), pinned_build.clone());
    policy.updated_at = Some(now_iso.to_string());
    store.save(&policy)?;

    Ok(PinBuildReceipt {
        component: component.as_str().to_string(),
        pinned_build,
        policy,
    })
}

/// Registers an Ed25519 reviewer public key (`pdd policy require-attestation <key>`).
pub fn require_attestation(
    store: &BuildPinStore,
    reviewer_pubkey_hex_raw: &str,
    now_iso: &str,
) -> Result<RequireAttestationReceipt, PinningError> {
    let normalized = normalize_ed25519_pubkey_hex(reviewer_pubkey_hex_raw)?;
    let mut policy = store.load()?;
    let added = if policy.required_reviewer_pubkeys.contains(&normalized) {
        false
    } else {
        policy.required_reviewer_pubkeys.push(normalized.clone());
        policy.required_reviewer_pubkeys.sort();
        policy.required_reviewer_pubkeys.dedup();
        policy.updated_at = Some(now_iso.to_string());
        store.save(&policy)?;
        true
    };
    Ok(RequireAttestationReceipt {
        added,
        reviewer_pubkey_hex: normalized,
        required_reviewer_pubkeys: policy.required_reviewer_pubkeys,
    })
}

fn verify_team_reviewer_signature(
    allowed_reviewers: &[String],
    component: Component,
    build_hash: &str,
    reviewer_pubkey_hex: Option<&str>,
    reviewer_signature_hex: Option<&str>,
) -> Result<(), PinningError> {
    let pk = reviewer_pubkey_hex
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            PinningError::ReviewerAttestationMissing(
                "team reviewer policy requires reviewer_pubkey_hex".into(),
            )
        })?;
    if !allowed_reviewers.contains(&pk) {
        return Err(PinningError::ReviewerAttestationMissing(format!(
            "reviewer key '{pk}' is not in configured required_reviewer_pubkeys"
        )));
    }
    let sig = reviewer_signature_hex
        .map(|s| s.trim().to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            PinningError::ReviewerAttestationMissing(
                "team reviewer policy requires reviewer_signature_hex".into(),
            )
        })?;
    let message = format!("{}:{build_hash}", component.as_str());
    let valid = verify_ed25519_hex(&pk, message.as_bytes(), &sig).unwrap_or(false);
    if !valid {
        return Err(PinningError::ReviewerAttestationInvalid(
            "Ed25519 reviewer signature did not verify over '<component>:<build_hash>'".into(),
        ));
    }
    Ok(())
}

fn refused(
    component: &str,
    pcr0_hash: &str,
    pinned_build_hash: Option<String>,
    error_code: &str,
    reason: impl Into<String>,
) -> NitroAttestationCheck {
    NitroAttestationCheck {
        component: component.to_string(),
        pcr0_hash: pcr0_hash.to_string(),
        pinned_build_hash,
        decision: AttestationDecision::Refused,
        approved: false,
        error_code: Some(error_code.to_string()),
        reason: reason.into(),
    }
}

/// Evaluates a fresh AWS Nitro enclave attestation against `BuildPinPolicy` in strict fail-closed
/// order (silence never approves a build).
pub fn verify_enclave_attestation(
    policy: &BuildPinPolicy,
    input: &NitroAttestationInput,
) -> NitroAttestationCheck {
    let comp_raw = if input.component.trim().is_empty() {
        "gateway"
    } else {
        input.component.trim()
    };
    let pcr0 = input.pcr0_hash.trim().to_ascii_lowercase();
    let pinned_hash = policy
        .pinned_builds
        .get(comp_raw)
        .map(|p| p.build_hash.clone());

    // 1. Component check
    let component = match Component::parse(comp_raw) {
        Some(c) => c,
        None => {
            return refused(
                comp_raw,
                &pcr0,
                None,
                "invalid_component",
                format!("Unsupported component '{comp_raw}'."),
            );
        }
    };
    let comp_str = component.as_str();
    let pinned_hash = pinned_hash.or_else(|| {
        policy
            .pinned_builds
            .get(comp_str)
            .map(|p| p.build_hash.clone())
    });

    // 2. Document signature check
    if !input.document_signature_valid {
        return refused(
            comp_str,
            &pcr0,
            pinned_hash,
            "attestation_signature_invalid",
            "AWS Nitro attestation document signature is invalid or unverified.",
        );
    }

    // 3. Fresh single-use nonce check
    let challenge = input.challenge_nonce.trim();
    let attested = input.attested_nonce.trim();
    if challenge.is_empty() || attested.is_empty() || challenge != attested {
        return refused(
            comp_str,
            &pcr0,
            pinned_hash,
            "nonce_mismatch",
            "Attested nonce does not match fresh single-use challenge nonce.",
        );
    }

    // 4. Timestamp freshness check (<= 300s skew, overflow-safe via abs_diff)
    if input.attested_timestamp_s <= 0 || input.now_s <= 0 {
        return refused(
            comp_str,
            &pcr0,
            pinned_hash,
            "attestation_stale",
            "Attestation timestamp or local clock must be positive Unix seconds.",
        );
    }
    let skew = input.now_s.abs_diff(input.attested_timestamp_s);
    if skew > (MAX_ATTESTATION_SKEW_SECONDS as u64) {
        return refused(
            comp_str,
            &pcr0,
            pinned_hash,
            "attestation_stale",
            format!(
                "Attestation timestamp skew ({skew}s) exceeds maximum allowed {MAX_ATTESTATION_SKEW_SECONDS}s."
            ),
        );
    }

    // 5. Node receiving key check
    let attested_pk = input.attested_node_pubkey_hex.trim().to_ascii_lowercase();
    let target_pk = input.target_node_pubkey_hex.trim().to_ascii_lowercase();
    if !is_valid_hex_of_len(&attested_pk, 64)
        || !is_valid_hex_of_len(&target_pk, 64)
        || attested_pk != target_pk
    {
        return refused(
            comp_str,
            &pcr0,
            pinned_hash,
            "node_pubkey_mismatch",
            "Attested node receiving public key does not match target node key.",
        );
    }

    // 6. SILENCE NEVER APPROVES A NEW BUILD
    let pinned_expected = match pinned_hash.as_deref().filter(|s| !s.is_empty()) {
        Some(h) => h.to_string(),
        None => {
            return refused(
                comp_str,
                &pcr0,
                None,
                "build_not_pinned",
                "No build hash is pinned locally for this component; silence never approves a build.",
            );
        }
    };

    // 7. Strict PCR0 image hash equality
    if !(is_valid_hex_of_len(&pcr0, 64) || is_valid_hex_of_len(&pcr0, 96))
        || pcr0 != pinned_expected
    {
        return refused(
            comp_str,
            &pcr0,
            Some(pinned_expected),
            "build_hash_mismatch",
            "Attested Nitro PCR0 image hash does not match locally pinned build hash.",
        );
    }

    // 8 & 9. Optional team reviewer attestation signature check
    if !policy.required_reviewer_pubkeys.is_empty() {
        if let Err(err) = verify_team_reviewer_signature(
            &policy.required_reviewer_pubkeys,
            component,
            &pcr0,
            input.reviewer_pubkey_hex.as_deref(),
            input.reviewer_signature_hex.as_deref(),
        ) {
            return refused(
                comp_str,
                &pcr0,
                Some(pinned_expected),
                err.code(),
                err.to_string(),
            );
        }
    }

    // 10. +48h HOLD gate check (Milestone 3 G-Hold wiring hook)
    if policy.enforce_hold_gate {
        let hold_blocked = match input.hold_state {
            Some(HoldState::ActiveHold) | Some(HoldState::MissingLog) => true,
            Some(HoldState::Clear) => false,
            None => input.switching_to_new_build,
        };
        if hold_blocked {
            return refused(
                comp_str,
                &pcr0,
                Some(pinned_expected),
                "active_hold_or_missing_log",
                "Refused switching to new build while a +48h HOLD is active or finalized log state is missing.",
            );
        }
    }

    NitroAttestationCheck {
        component: comp_str.to_string(),
        pcr0_hash: pcr0,
        pinned_build_hash: Some(pinned_expected),
        decision: AttestationDecision::Approved,
        approved: true,
        error_code: None,
        reason: "Fresh Nitro attestation verified against pinned build.".to_string(),
    }
}

/// End-to-end verification of a `SignedNitroAttestationDocument` against an attestation root key
/// and local `BuildPinPolicy`.
#[allow(clippy::too_many_arguments)]
pub fn verify_signed_nitro_document(
    policy: &BuildPinPolicy,
    component: Component,
    doc: &SignedNitroAttestationDocument,
    attestation_root_pubkey_hex: &str,
    challenge_nonce: &str,
    target_node_pubkey_hex: &str,
    now_s: i64,
    reviewer_pubkey_hex: Option<&str>,
    reviewer_signature_hex: Option<&str>,
    hold_state: Option<HoldState>,
    switching_to_new_build: bool,
) -> NitroAttestationCheck {
    let (payload, sig_valid) = match doc.parse_and_verify_signature(attestation_root_pubkey_hex) {
        Ok(res) => res,
        Err(err) => {
            return refused(
                component.as_str(),
                "",
                policy
                    .pinned_builds
                    .get(component.as_str())
                    .map(|p| p.build_hash.clone()),
                "attestation_signature_invalid",
                format!("Failed parsing Nitro attestation document: {err}"),
            );
        }
    };
    let pcr0 = payload.pcrs.get(&0).cloned().unwrap_or_default();
    let input = NitroAttestationInput {
        component: component.as_str().to_string(),
        challenge_nonce: challenge_nonce.to_string(),
        attested_nonce: payload.nonce,
        attested_timestamp_s: payload.timestamp_s,
        now_s,
        pcr0_hash: pcr0,
        attested_node_pubkey_hex: payload.public_key_hex,
        target_node_pubkey_hex: target_node_pubkey_hex.to_string(),
        document_signature_valid: sig_valid,
        reviewer_pubkey_hex: reviewer_pubkey_hex.map(str::to_string),
        reviewer_signature_hex: reviewer_signature_hex.map(str::to_string),
        hold_state,
        switching_to_new_build,
    };
    verify_enclave_attestation(policy, &input)
}
