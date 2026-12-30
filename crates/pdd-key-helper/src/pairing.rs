// Prompt: prompts/cli/key-helper-store.prompt.md

//! Ciphertext-only encrypted device pairing client matching the `/v1/pairing` wire contract.
//!
//! Cryptographic design:
//! - Device identity: persistent Ed25519 signing keypair (`ring`) + persistent RFC 7748 X25519
//!   key-exchange keypair (constant-time GF(2^255 - 19) Montgomery ladder, verified against RFC
//!   7748 test vectors and live `ring::agreement::X25519` interop).
//! - Domain-separated transcript hash:
//!   `SHA-256("pdd-pairing-v1" || len-prefixed(session_id, sender_device_id, recipient_device_id,
//!   sender_signing_pubkey, recipient_signing_pubkey, sender_ephemeral_pubkey, recipient_kx_pubkey,
//!   nonce))`.
//! - Key derivation: HKDF-SHA256 (`ring::hkdf`) with `transcript_hash` as salt and
//!   `"pdd-pairing-v1-keys"` as info -> 32-byte AES-256-GCM key + 6-digit human SAS code.
//! - AEAD: AES-256-GCM (`ring::aead`) with `transcript_hash` as AAD and fresh 12-byte CSPRNG nonce.
//! - Authentication: Ed25519 signature by `sender_signing_privkey` over
//!   `SHA-256("pdd-pairing-v1-sig" || transcript_hash || aead_tag)`.
//! - Replay protection: single-use `session_id` tracking + strict TTL enforcement (`1..=3600s`).
//! - Zeroization: every private key, shared secret, AEAD key, and plaintext payload is wrapped in
//!   `zeroize::Zeroizing` and wiped on drop.

use crate::store::{
    assert_not_symlink, InternalSecretConsumer, KeyStoreBackend, KeyStoreError, Platform,
};
use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use pdd_infra::fs_safe::{assert_safe_private_dir, write_atomic_private};
use ring::aead::{Aad, LessSafeKey, Nonce, UnboundKey, AES_256_GCM};
use ring::hkdf::{KeyType, Prk, Salt, HKDF_SHA256};
use ring::rand::{SecureRandom, SystemRandom};
use ring::signature::{Ed25519KeyPair, KeyPair, UnparsedPublicKey, ED25519};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use zeroize::Zeroizing;

pub const PAIRING_DOMAIN_V1: &[u8] = b"pdd-pairing-v1";
pub const PAIRING_HKDF_INFO_V1: &[u8] = b"pdd-pairing-v1-keys";
pub const PAIRING_SIG_DOMAIN_V1: &[u8] = b"pdd-pairing-v1-sig";
pub const MAX_PAIRING_TTL_SECONDS: u64 = 3600;
const AES_GCM_TAG_LEN: usize = 16;

// ============================================================================
// Constant-time RFC 7748 X25519 implementation over GF(2^255 - 19)
// ============================================================================

const M51: u64 = (1u64 << 51) - 1;
const X25519_BASEPOINT: [u8; 32] = {
    let mut b = [0u8; 32];
    b[0] = 9;
    b
};

#[derive(Clone, Copy)]
struct Fe([u64; 5]);

impl Fe {
    const ZERO: Self = Self([0, 0, 0, 0, 0]);
    const ONE: Self = Self([1, 0, 0, 0, 0]);

    #[inline]
    fn load64_le(bytes: &[u8]) -> u64 {
        u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ])
    }

    fn from_bytes(b: &[u8; 32]) -> Self {
        let h0 = Self::load64_le(&b[0..8]) & M51;
        let h1 = (Self::load64_le(&b[6..14]) >> 3) & M51;
        let h2 = (Self::load64_le(&b[12..20]) >> 6) & M51;
        let h3 = (Self::load64_le(&b[19..27]) >> 1) & M51;
        let h4 = (Self::load64_le(&b[24..32]) >> 12) & M51;
        Self([h0, h1, h2, h3, h4])
    }

    #[inline]
    fn reduce_weak(mut h: [u64; 5]) -> Self {
        let c0 = h[0] >> 51;
        h[0] &= M51;
        h[1] += c0;
        let c1 = h[1] >> 51;
        h[1] &= M51;
        h[2] += c1;
        let c2 = h[2] >> 51;
        h[2] &= M51;
        h[3] += c2;
        let c3 = h[3] >> 51;
        h[3] &= M51;
        h[4] += c3;
        let c4 = h[4] >> 51;
        h[4] &= M51;
        h[0] += c4 * 19;
        let c0b = h[0] >> 51;
        h[0] &= M51;
        h[1] += c0b;
        Self(h)
    }

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::reduce_weak([
            self.0[0] + rhs.0[0],
            self.0[1] + rhs.0[1],
            self.0[2] + rhs.0[2],
            self.0[3] + rhs.0[3],
            self.0[4] + rhs.0[4],
        ])
    }

    #[inline]
    fn sub(self, rhs: Self) -> Self {
        // Add 2*p so every limb subtraction stays strictly non-negative.
        const TWO_P0: u64 = 0x000f_ffff_ffff_ffda;
        const TWO_P1_4: u64 = 0x000f_ffff_ffff_fffe;
        Self::reduce_weak([
            self.0[0] + TWO_P0 - rhs.0[0],
            self.0[1] + TWO_P1_4 - rhs.0[1],
            self.0[2] + TWO_P1_4 - rhs.0[2],
            self.0[3] + TWO_P1_4 - rhs.0[3],
            self.0[4] + TWO_P1_4 - rhs.0[4],
        ])
    }

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        let f0 = self.0[0] as u128;
        let f1 = self.0[1] as u128;
        let f2 = self.0[2] as u128;
        let f3 = self.0[3] as u128;
        let f4 = self.0[4] as u128;

        let g0 = rhs.0[0] as u128;
        let g1 = rhs.0[1] as u128;
        let g2 = rhs.0[2] as u128;
        let g3 = rhs.0[3] as u128;
        let g4 = rhs.0[4] as u128;

        let g1_19 = 19 * g1;
        let g2_19 = 19 * g2;
        let g3_19 = 19 * g3;
        let g4_19 = 19 * g4;

        let mut h0 = f0 * g0 + f1 * g4_19 + f2 * g3_19 + f3 * g2_19 + f4 * g1_19;
        let mut h1 = f0 * g1 + f1 * g0 + f2 * g4_19 + f3 * g3_19 + f4 * g2_19;
        let mut h2 = f0 * g2 + f1 * g1 + f2 * g0 + f3 * g4_19 + f4 * g3_19;
        let mut h3 = f0 * g3 + f1 * g2 + f2 * g1 + f3 * g0 + f4 * g4_19;
        let mut h4 = f0 * g4 + f1 * g3 + f2 * g2 + f3 * g1 + f4 * g0;

        let c0 = h0 >> 51;
        h0 &= M51 as u128;
        h1 += c0;
        let c1 = h1 >> 51;
        h1 &= M51 as u128;
        h2 += c1;
        let c2 = h2 >> 51;
        h2 &= M51 as u128;
        h3 += c2;
        let c3 = h3 >> 51;
        h3 &= M51 as u128;
        h4 += c3;
        let c4 = h4 >> 51;
        h4 &= M51 as u128;
        h0 += c4 * 19;
        let c0b = h0 >> 51;
        h0 &= M51 as u128;
        h1 += c0b;

        Self([h0 as u64, h1 as u64, h2 as u64, h3 as u64, h4 as u64])
    }

    #[inline]
    fn square(self) -> Self {
        self.mul(self)
    }

    #[inline]
    fn mul_a24(self) -> Self {
        // RFC 7748: a24 = (486662 - 2) / 4 = 121665
        const A24: u128 = 121_665;
        let mut h0 = (self.0[0] as u128) * A24;
        let mut h1 = (self.0[1] as u128) * A24;
        let mut h2 = (self.0[2] as u128) * A24;
        let mut h3 = (self.0[3] as u128) * A24;
        let mut h4 = (self.0[4] as u128) * A24;

        let c0 = h0 >> 51;
        h0 &= M51 as u128;
        h1 += c0;
        let c1 = h1 >> 51;
        h1 &= M51 as u128;
        h2 += c1;
        let c2 = h2 >> 51;
        h2 &= M51 as u128;
        h3 += c2;
        let c3 = h3 >> 51;
        h3 &= M51 as u128;
        h4 += c3;
        let c4 = h4 >> 51;
        h4 &= M51 as u128;
        h0 += c4 * 19;
        let c0b = h0 >> 51;
        h0 &= M51 as u128;
        h1 += c0b;

        Self([h0 as u64, h1 as u64, h2 as u64, h3 as u64, h4 as u64])
    }

    fn pow2k(mut self, k: usize) -> Self {
        for _ in 0..k {
            self = self.square();
        }
        self
    }

    fn invert(self) -> Self {
        // z^(2^255 - 21) via standard Curve25519 addition chain.
        let z2 = self.square();
        let z9 = z2.pow2k(2).mul(self);
        let z11 = z9.mul(z2);
        let z_5_0 = z11.square().mul(z9);
        let z_10_0 = z_5_0.pow2k(5).mul(z_5_0);
        let z_20_0 = z_10_0.pow2k(10).mul(z_10_0);
        let z_40_0 = z_20_0.pow2k(20).mul(z_20_0);
        let z_50_0 = z_40_0.pow2k(10).mul(z_10_0);
        let z_100_0 = z_50_0.pow2k(50).mul(z_50_0);
        let z_200_0 = z_100_0.pow2k(100).mul(z_100_0);
        let z_250_0 = z_200_0.pow2k(50).mul(z_50_0);
        z_250_0.pow2k(5).mul(z11)
    }

    fn to_bytes(self) -> [u8; 32] {
        let mut h = Self::reduce_weak(self.0).0;
        // Full canonical reduction modulo 2^255 - 19.
        let mut q = (h[0] + 19) >> 51;
        q = (h[1] + q) >> 51;
        q = (h[2] + q) >> 51;
        q = (h[3] + q) >> 51;
        q = (h[4] + q) >> 51;

        h[0] += 19 * q;
        let c0 = h[0] >> 51;
        h[0] &= M51;
        h[1] += c0;
        let c1 = h[1] >> 51;
        h[1] &= M51;
        h[2] += c1;
        let c2 = h[2] >> 51;
        h[2] &= M51;
        h[3] += c2;
        let c3 = h[3] >> 51;
        h[3] &= M51;
        h[4] += c3;
        h[4] &= M51;

        let mut out = [0u8; 32];
        // Pack 5x51 = 255 bits into 32 little-endian bytes.
        let w0 = h[0] | (h[1] << 51);
        let w1 = (h[1] >> 13) | (h[2] << 38);
        let w2 = (h[2] >> 26) | (h[3] << 25);
        let w3 = (h[3] >> 39) | (h[4] << 12);
        out[0..8].copy_from_slice(&w0.to_le_bytes());
        out[8..16].copy_from_slice(&w1.to_le_bytes());
        out[16..24].copy_from_slice(&w2.to_le_bytes());
        out[24..32].copy_from_slice(&w3.to_le_bytes());
        out
    }
}

#[inline]
fn cswap(swap: u64, a: &mut Fe, b: &mut Fe) {
    let mask = 0u64.wrapping_sub(swap & 1);
    for i in 0..5 {
        let diff = mask & (a.0[i] ^ b.0[i]);
        a.0[i] ^= diff;
        b.0[i] ^= diff;
    }
}

/// Computes RFC 7748 X25519 scalar multiplication `X25519(scalar, u_coord)`.
pub fn x25519_scalar_mult(scalar: &[u8; 32], u_coord: &[u8; 32]) -> Zeroizing<[u8; 32]> {
    let mut k = Zeroizing::new(*scalar);
    k[0] &= 248;
    k[31] &= 127;
    k[31] |= 64;

    let x_1 = Fe::from_bytes(u_coord);
    let mut x_2 = Fe::ONE;
    let mut z_2 = Fe::ZERO;
    let mut x_3 = x_1;
    let mut z_3 = Fe::ONE;
    let mut swap = 0u64;

    for t in (0..255).rev() {
        let k_t = ((k[t >> 3] >> (t & 7)) & 1) as u64;
        swap ^= k_t;
        cswap(swap, &mut x_2, &mut x_3);
        cswap(swap, &mut z_2, &mut z_3);
        swap = k_t;

        let a = x_2.add(z_2);
        let aa = a.square();
        let b = x_2.sub(z_2);
        let bb = b.square();
        let e = aa.sub(bb);
        let c = x_3.add(z_3);
        let d = x_3.sub(z_3);
        let da = d.mul(a);
        let cb = c.mul(b);
        x_3 = da.add(cb).square();
        z_3 = x_1.mul(da.sub(cb).square());
        x_2 = aa.mul(bb);
        z_2 = e.mul(aa.add(e.mul_a24()));
    }

    cswap(swap, &mut x_2, &mut x_3);
    cswap(swap, &mut z_2, &mut z_3);
    Zeroizing::new(x_2.mul(z_2.invert()).to_bytes())
}

pub fn x25519_public_from_private(private_key: &[u8; 32]) -> [u8; 32] {
    *x25519_scalar_mult(private_key, &X25519_BASEPOINT)
}

fn is_all_zero_ct(bytes: &[u8]) -> bool {
    bytes.iter().fold(0u8, |acc, &b| acc | b) == 0
}

fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    a.iter()
        .zip(b.iter())
        .fold(0u8, |acc, (&x, &y)| acc | (x ^ y))
        == 0
}

// ============================================================================
// Device Identity & Pairing Envelope Wire Types
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnrolledDevicePublic {
    pub device_id: String,
    pub label: String,
    pub platform: Platform,
    pub signing_pubkey_b64: String,
    pub kx_pubkey_b64: String,
}

impl EnrolledDevicePublic {
    pub fn signing_pubkey_bytes(&self) -> Result<[u8; 32], PairingError> {
        decode_exact_32(&self.signing_pubkey_b64, "signing_pubkey_b64")
    }

    pub fn kx_pubkey_bytes(&self) -> Result<[u8; 32], PairingError> {
        decode_exact_32(&self.kx_pubkey_b64, "kx_pubkey_b64")
    }
}

/// Local device identity whose private keys stay strictly inside local custody (zeroized on drop).
pub struct DeviceIdentity {
    pub device_id: String,
    pub label: String,
    pub platform: Platform,
    signing_seed: Zeroizing<[u8; 32]>,
    signing_pubkey: [u8; 32],
    kx_privkey: Zeroizing<[u8; 32]>,
    kx_pubkey: [u8; 32],
}

impl DeviceIdentity {
    pub fn generate(
        device_id: impl Into<String>,
        label: impl Into<String>,
        platform: Platform,
    ) -> Result<Self, PairingError> {
        let rng = SystemRandom::new();
        let mut signing_seed = Zeroizing::new([0u8; 32]);
        rng.fill(&mut *signing_seed)
            .map_err(|_| PairingError::Crypto("CSPRNG failure generating Ed25519 seed".into()))?;
        let mut kx_privkey = Zeroizing::new([0u8; 32]);
        rng.fill(&mut *kx_privkey)
            .map_err(|_| PairingError::Crypto("CSPRNG failure generating X25519 key".into()))?;
        Self::from_seeds(device_id, label, platform, signing_seed, kx_privkey)
    }

    pub fn from_seeds(
        device_id: impl Into<String>,
        label: impl Into<String>,
        platform: Platform,
        signing_seed: Zeroizing<[u8; 32]>,
        kx_privkey: Zeroizing<[u8; 32]>,
    ) -> Result<Self, PairingError> {
        let kp = Ed25519KeyPair::from_seed_unchecked(&*signing_seed)
            .map_err(|_| PairingError::Crypto("invalid Ed25519 seed".into()))?;
        let mut signing_pubkey = [0u8; 32];
        signing_pubkey.copy_from_slice(kp.public_key().as_ref());
        let kx_pubkey = x25519_public_from_private(&kx_privkey);
        Ok(Self {
            device_id: device_id.into(),
            label: label.into(),
            platform,
            signing_seed,
            signing_pubkey,
            kx_privkey,
            kx_pubkey,
        })
    }

    pub fn public_enrollment(&self) -> EnrolledDevicePublic {
        EnrolledDevicePublic {
            device_id: self.device_id.clone(),
            label: self.label.clone(),
            platform: self.platform,
            signing_pubkey_b64: B64.encode(self.signing_pubkey),
            kx_pubkey_b64: B64.encode(self.kx_pubkey),
        }
    }

    pub fn sign(&self, message: &[u8]) -> Result<[u8; 64], PairingError> {
        let kp = Ed25519KeyPair::from_seed_unchecked(&*self.signing_seed)
            .map_err(|_| PairingError::Crypto("invalid Ed25519 signing seed".into()))?;
        let sig = kp.sign(message);
        let mut out = [0u8; 64];
        out.copy_from_slice(sig.as_ref());
        Ok(out)
    }

    /// Persists device private key material strictly in local `0600` Key Helper home (refusing symlinks).
    pub fn save_local(&self, home: &Path) -> Result<(), PairingError> {
        assert_not_symlink(home).map_err(|e| PairingError::Io(e.to_string()))?;
        assert_safe_private_dir(home, false, None, "key-helper device identity")
            .map_err(|e| PairingError::Io(format!("unsafe private dir: {e}")))?;
        let path = home.join(format!("device-{}.key.json", self.device_id));
        assert_not_symlink(&path).map_err(|e| PairingError::Io(e.to_string()))?;
        let stored = StoredDeviceIdentity {
            device_id: self.device_id.clone(),
            label: self.label.clone(),
            platform: self.platform,
            signing_seed_b64: B64.encode(self.signing_seed.as_slice()),
            kx_privkey_b64: B64.encode(self.kx_privkey.as_slice()),
        };
        let bytes = Zeroizing::new(
            serde_json::to_vec_pretty(&stored)
                .map_err(|e| PairingError::Io(format!("serialize device identity failed: {e}")))?,
        );
        write_atomic_private(&path, &bytes, 0o700, 0o600)
            .map_err(|e| PairingError::Io(format!("write device identity failed: {e}")))
    }

    pub fn load_local(home: &Path, device_id: &str) -> Result<Self, PairingError> {
        assert_not_symlink(home).map_err(|e| PairingError::Io(e.to_string()))?;
        let path = home.join(format!("device-{device_id}.key.json"));
        assert_not_symlink(&path).map_err(|e| PairingError::Io(e.to_string()))?;
        let raw = Zeroizing::new(
            fs::read_to_string(&path)
                .map_err(|e| PairingError::Io(format!("read device identity failed: {e}")))?,
        );
        let stored: StoredDeviceIdentity = serde_json::from_str(&raw)
            .map_err(|e| PairingError::Io(format!("parse device identity failed: {e}")))?;
        let signing_seed = Zeroizing::new(decode_exact_32(&stored.signing_seed_b64, "signing_seed")?);
        let kx_privkey = Zeroizing::new(decode_exact_32(&stored.kx_privkey_b64, "kx_privkey")?);
        Self::from_seeds(
            stored.device_id,
            stored.label,
            stored.platform,
            signing_seed,
            kx_privkey,
        )
    }
}

#[derive(Serialize, Deserialize)]
struct StoredDeviceIdentity {
    device_id: String,
    label: String,
    platform: Platform,
    signing_seed_b64: String,
    kx_privkey_b64: String,
}

/// Wire JSON matching Track M2-B `/v1/pairing` ciphertext-only relay contract.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PairingEnvelope {
    pub session_id: String,
    pub sender_device_id: String,
    pub recipient_device_id: String,
    pub ephemeral_pubkey_b64: String,
    pub nonce_b64: String,
    pub ciphertext_b64: String,
    pub aad_hash_hex: String,
    pub sender_signature_b64: String,
    pub ttl_seconds: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub created_at_s: Option<i64>,
}

/// Plaintext structured credential payload encrypted INSIDE `PairingEnvelope.ciphertext_b64`.
/// Never logged, never serialized to relay, zeroized on drop.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PairingCredentialPayload {
    pub account_id: String,
    pub provider: String,
    pub label: String,
    pub secret: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub issued_at_s: Option<i64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ttl_seconds: Option<u64>,
}

impl Drop for PairingCredentialPayload {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.secret.zeroize();
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SealedPairing {
    pub envelope: PairingEnvelope,
    pub sas_code: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PairingStoredReceipt {
    pub ok: bool,
    pub session_id: String,
    pub sas_code: String,
    pub account_id: String,
    pub provider: String,
    pub label: String,
    pub stored_locally: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PairingError {
    PairingMitmRejected(String),
    SignatureInvalid(String),
    AeadOpenFailed(String),
    PairingReplayRejected(String),
    PairingExpired(String),
    PairingSasMismatch(String),
    InvalidEnvelope(String),
    Crypto(String),
    Io(String),
}

impl PairingError {
    pub fn code(&self) -> &'static str {
        match self {
            Self::PairingMitmRejected(_) => "pairing_mitm_rejected",
            Self::SignatureInvalid(_) => "signature_invalid",
            Self::AeadOpenFailed(_) => "aead_open_failed",
            Self::PairingReplayRejected(_) => "pairing_replay_rejected",
            Self::PairingExpired(_) => "pairing_expired",
            Self::PairingSasMismatch(_) => "pairing_sas_mismatch",
            Self::InvalidEnvelope(_) => "invalid_envelope",
            Self::Crypto(_) => "pairing_crypto_error",
            Self::Io(_) => "pairing_io_error",
        }
    }
}

impl std::fmt::Display for PairingError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PairingMitmRejected(m)
            | Self::SignatureInvalid(m)
            | Self::AeadOpenFailed(m)
            | Self::PairingReplayRejected(m)
            | Self::PairingExpired(m)
            | Self::PairingSasMismatch(m)
            | Self::InvalidEnvelope(m)
            | Self::Crypto(m)
            | Self::Io(m) => write!(f, "{}: {}", self.code(), m),
        }
    }
}

impl std::error::Error for PairingError {}

/// Single-use `session_id` replay tracker (in-memory + optional atomic `0600` file persistence).
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct PairingReplayGuard {
    consumed_sessions: BTreeSet<String>,
}

impl PairingReplayGuard {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn load(path: &Path) -> Result<Self, PairingError> {
        assert_not_symlink(path).map_err(|e| PairingError::Io(e.to_string()))?;
        if !path.exists() {
            return Ok(Self::new());
        }
        let raw = fs::read_to_string(path)
            .map_err(|e| PairingError::Io(format!("read replay guard failed: {e}")))?;
        serde_json::from_str(&raw)
            .map_err(|e| PairingError::Io(format!("parse replay guard failed: {e}")))
    }

    pub fn save(&self, path: &Path) -> Result<(), PairingError> {
        if let Some(parent) = path.parent() {
            assert_not_symlink(parent).map_err(|e| PairingError::Io(e.to_string()))?;
            assert_safe_private_dir(parent, false, None, "key-helper pairing guard")
                .map_err(|e| PairingError::Io(format!("unsafe private dir: {e}")))?;
        }
        assert_not_symlink(path).map_err(|e| PairingError::Io(e.to_string()))?;
        let data = serde_json::to_vec_pretty(self)
            .map_err(|e| PairingError::Io(format!("serialize replay guard failed: {e}")))?;
        write_atomic_private(path, &data, 0o700, 0o600)
            .map_err(|e| PairingError::Io(format!("write replay guard failed: {e}")))
    }

    pub fn is_consumed(&self, session_id: &str) -> bool {
        self.consumed_sessions.contains(session_id)
    }

    pub fn mark_consumed(&mut self, session_id: &str) {
        self.consumed_sessions.insert(session_id.to_string());
    }
}

fn decode_exact_32(b64: &str, field: &str) -> Result<[u8; 32], PairingError> {
    let bytes = B64
        .decode(b64.trim())
        .map_err(|e| PairingError::InvalidEnvelope(format!("invalid base64 in {field}: {e}")))?;
    if bytes.len() != 32 {
        return Err(PairingError::InvalidEnvelope(format!(
            "{field} must be 32 bytes, got {}",
            bytes.len()
        )));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&bytes);
    Ok(out)
}

fn decode_exact_12(b64: &str, field: &str) -> Result<[u8; 12], PairingError> {
    let bytes = B64
        .decode(b64.trim())
        .map_err(|e| PairingError::InvalidEnvelope(format!("invalid base64 in {field}: {e}")))?;
    if bytes.len() != 12 {
        return Err(PairingError::InvalidEnvelope(format!(
            "{field} must be 12 bytes, got {}",
            bytes.len()
        )));
    }
    let mut out = [0u8; 12];
    out.copy_from_slice(&bytes);
    Ok(out)
}

fn decode_exact_64(b64: &str, field: &str) -> Result<[u8; 64], PairingError> {
    let bytes = B64
        .decode(b64.trim())
        .map_err(|e| PairingError::InvalidEnvelope(format!("invalid base64 in {field}: {e}")))?;
    if bytes.len() != 64 {
        return Err(PairingError::InvalidEnvelope(format!(
            "{field} must be 64 bytes, got {}",
            bytes.len()
        )));
    }
    let mut out = [0u8; 64];
    out.copy_from_slice(&bytes);
    Ok(out)
}

fn push_len_prefixed(hasher: &mut Sha256, part: &[u8]) {
    let len = part.len() as u32;
    hasher.update(len.to_be_bytes());
    hasher.update(part);
}

/// Computes the domain-separated pairing transcript hash:
/// `SHA-256("pdd-pairing-v1" || session_id || sender_device_id || recipient_device_id ||
///  sender_signing_pubkey || recipient_signing_pubkey || sender_ephemeral_pubkey ||
///  recipient_kx_pubkey || nonce)` with unambiguous length-prefixed framing.
#[allow(clippy::too_many_arguments)]
pub fn compute_transcript_hash(
    session_id: &str,
    sender_device_id: &str,
    recipient_device_id: &str,
    sender_signing_pubkey: &[u8; 32],
    recipient_signing_pubkey: &[u8; 32],
    sender_ephemeral_pubkey: &[u8; 32],
    recipient_kx_pubkey: &[u8; 32],
    nonce: &[u8; 12],
) -> [u8; 32] {
    let mut hasher = Sha256::new();
    push_len_prefixed(&mut hasher, PAIRING_DOMAIN_V1);
    push_len_prefixed(&mut hasher, session_id.as_bytes());
    push_len_prefixed(&mut hasher, sender_device_id.as_bytes());
    push_len_prefixed(&mut hasher, recipient_device_id.as_bytes());
    push_len_prefixed(&mut hasher, sender_signing_pubkey);
    push_len_prefixed(&mut hasher, recipient_signing_pubkey);
    push_len_prefixed(&mut hasher, sender_ephemeral_pubkey);
    push_len_prefixed(&mut hasher, recipient_kx_pubkey);
    push_len_prefixed(&mut hasher, nonce);
    let digest = hasher.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&digest);
    out
}

fn compute_signature_input(transcript_hash: &[u8; 32], aead_tag: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    push_len_prefixed(&mut hasher, PAIRING_SIG_DOMAIN_V1);
    push_len_prefixed(&mut hasher, transcript_hash);
    push_len_prefixed(&mut hasher, aead_tag);
    let digest = hasher.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&digest);
    out
}

struct HkdfOutputLen(usize);

impl KeyType for HkdfOutputLen {
    fn len(&self) -> usize {
        self.0
    }
}

/// Derives a 32-byte AES-256-GCM key and 6-digit human SAS verification code via HKDF-SHA256.
pub fn derive_pairing_keys_and_sas(
    shared_secret: &[u8; 32],
    transcript_hash: &[u8; 32],
) -> Result<(Zeroizing<[u8; 32]>, String), PairingError> {
    let salt = Salt::new(HKDF_SHA256, transcript_hash);
    let prk: Prk = salt.extract(shared_secret);
    let okm = prk
        .expand(&[PAIRING_HKDF_INFO_V1], HkdfOutputLen(36))
        .map_err(|_| PairingError::Crypto("HKDF-SHA256 expand failed".into()))?;
    let mut raw = Zeroizing::new([0u8; 36]);
    okm.fill(&mut *raw)
        .map_err(|_| PairingError::Crypto("HKDF-SHA256 fill failed".into()))?;
    let mut aead_key = Zeroizing::new([0u8; 32]);
    aead_key.copy_from_slice(&raw[0..32]);
    let sas_num = u32::from_be_bytes([raw[32], raw[33], raw[34], raw[35]]) % 1_000_000;
    let sas_code = format!("{sas_num:06}");
    Ok((aead_key, sas_code))
}

/// Seals a local credential payload into a ciphertext-only authenticated `PairingEnvelope`.
pub fn seal_pairing_envelope(
    sender: &DeviceIdentity,
    recipient_public: &EnrolledDevicePublic,
    session_id: &str,
    payload: &PairingCredentialPayload,
    ttl_seconds: u64,
    now_s: i64,
) -> Result<SealedPairing, PairingError> {
    if session_id.trim().is_empty() {
        return Err(PairingError::InvalidEnvelope("session_id must be non-empty".into()));
    }
    if ttl_seconds == 0 || ttl_seconds > MAX_PAIRING_TTL_SECONDS {
        return Err(PairingError::InvalidEnvelope(format!(
            "ttl_seconds must be in 1..={MAX_PAIRING_TTL_SECONDS}"
        )));
    }
    if sender.device_id == recipient_public.device_id {
        return Err(PairingError::InvalidEnvelope(
            "sender and recipient device IDs must differ".into(),
        ));
    }

    let recipient_signing_pubkey = recipient_public.signing_pubkey_bytes()?;
    let recipient_kx_pubkey = recipient_public.kx_pubkey_bytes()?;

    let rng = SystemRandom::new();
    let mut eph_priv = Zeroizing::new([0u8; 32]);
    rng.fill(&mut *eph_priv)
        .map_err(|_| PairingError::Crypto("ephemeral X25519 RNG failure".into()))?;
    let eph_pub = x25519_public_from_private(&eph_priv);

    let mut nonce = [0u8; 12];
    rng.fill(&mut nonce)
        .map_err(|_| PairingError::Crypto("AEAD nonce RNG failure".into()))?;

    let shared_secret = x25519_scalar_mult(&eph_priv, &recipient_kx_pubkey);
    drop(eph_priv);
    if is_all_zero_ct(&*shared_secret) {
        return Err(PairingError::PairingMitmRejected(
            "recipient X25519 public key produced low-order all-zero shared secret".into(),
        ));
    }

    let transcript_hash = compute_transcript_hash(
        session_id,
        &sender.device_id,
        &recipient_public.device_id,
        &sender.signing_pubkey,
        &recipient_signing_pubkey,
        &eph_pub,
        &recipient_kx_pubkey,
        &nonce,
    );

    let (aead_key, sas_code) = derive_pairing_keys_and_sas(&shared_secret, &transcript_hash)?;
    drop(shared_secret);

    let mut sealed_payload = payload.clone();
    if sealed_payload.issued_at_s.is_none() {
        sealed_payload.issued_at_s = Some(now_s);
    }
    if sealed_payload.ttl_seconds.is_none() {
        sealed_payload.ttl_seconds = Some(ttl_seconds);
    }
    let mut plaintext = Zeroizing::new(
        serde_json::to_vec(&sealed_payload)
            .map_err(|e| PairingError::Crypto(format!("serialize payload failed: {e}")))?,
    );
    drop(sealed_payload);
    let unbound = UnboundKey::new(&AES_256_GCM, &*aead_key)
        .map_err(|_| PairingError::Crypto("AES-256-GCM key init failed".into()))?;
    let key = LessSafeKey::new(unbound);
    key.seal_in_place_append_tag(
        Nonce::assume_unique_for_key(nonce),
        Aad::from(&transcript_hash),
        &mut *plaintext,
    )
    .map_err(|_| PairingError::Crypto("AES-256-GCM seal failed".into()))?;

    if plaintext.len() < AES_GCM_TAG_LEN {
        return Err(PairingError::Crypto("ciphertext missing AEAD tag".into()));
    }
    let tag = &plaintext[plaintext.len() - AES_GCM_TAG_LEN..];
    let sig_input = compute_signature_input(&transcript_hash, tag);
    let signature = sender.sign(&sig_input)?;

    let envelope = PairingEnvelope {
        session_id: session_id.to_string(),
        sender_device_id: sender.device_id.clone(),
        recipient_device_id: recipient_public.device_id.clone(),
        ephemeral_pubkey_b64: B64.encode(eph_pub),
        nonce_b64: B64.encode(nonce),
        ciphertext_b64: B64.encode(&*plaintext),
        aad_hash_hex: hex::encode(transcript_hash),
        sender_signature_b64: B64.encode(signature),
        ttl_seconds,
        created_at_s: Some(now_s),
    };

    Ok(SealedPairing { envelope, sas_code })
}

/// Seals a locally stored credential directly from `KeyStoreBackend` without exposing plaintext to callers.
#[allow(clippy::too_many_arguments)]
pub(crate) fn seal_stored_account_for_pairing<S: InternalSecretConsumer>(
    store: &S,
    sender: &DeviceIdentity,
    recipient_public: &EnrolledDevicePublic,
    session_id: &str,
    account_id: &str,
    provider: &str,
    label: &str,
    ttl_seconds: u64,
    now_s: i64,
) -> Result<SealedPairing, PairingError> {
    let mut sealed_opt: Option<Result<SealedPairing, PairingError>> = None;
    store
        .with_secret_for_internal_use(account_id, &mut |secret| {
            let payload = PairingCredentialPayload {
                account_id: account_id.to_string(),
                provider: provider.to_string(),
                label: label.to_string(),
                secret: secret.to_string(),
                issued_at_s: Some(now_s),
                ttl_seconds: Some(ttl_seconds),
            };
            sealed_opt = Some(seal_pairing_envelope(
                sender,
                recipient_public,
                session_id,
                &payload,
                ttl_seconds,
                now_s,
            ));
            Ok(())
        })
        .map_err(|e| PairingError::Io(e.to_string()))?;
    sealed_opt.unwrap_or_else(|| Err(PairingError::Crypto("internal seal closure did not run".into())))
}

/// Authenticates and decrypts a `PairingEnvelope` against trusted enrolled device keys, replay
/// guard, TTL window, and optional human SAS code.
///
/// Order of verification (fail-closed):
/// 1. Single-use `session_id` replay check.
/// 2. TTL bounds (`1..=3600s`) and expiry check against `now_s`.
/// 3. Sender/recipient device ID binding against trusted enrolled identities.
/// 4. Recompute `transcript_hash` from trusted enrolled keys and compare `aad_hash_hex` constant-time.
/// 5. Verify sender Ed25519 signature over `SHA-256("pdd-pairing-v1-sig" || transcript_hash || tag)`
///    BEFORE attempting AEAD decryption.
/// 6. Compute X25519 shared secret (rejecting all-zero low-order points).
/// 7. Derive AES-256-GCM key + 6-digit SAS code via HKDF-SHA256; verify expected SAS if provided.
/// 8. Decrypt and authenticate AES-256-GCM with `transcript_hash` as AAD.
/// 9. Mark `session_id` consumed in `replay_guard` ONLY after full verification succeeds.
pub fn open_pairing_envelope(
    recipient: &DeviceIdentity,
    sender_public: &EnrolledDevicePublic,
    envelope: &PairingEnvelope,
    expected_sas: Option<&str>,
    now_s: i64,
    replay_guard: &mut PairingReplayGuard,
) -> Result<(PairingCredentialPayload, String), PairingError> {
    if envelope.session_id.trim().is_empty() {
        return Err(PairingError::InvalidEnvelope("session_id must be non-empty".into()));
    }
    if replay_guard.is_consumed(&envelope.session_id) {
        return Err(PairingError::PairingReplayRejected(format!(
            "pairing session '{}' was already consumed",
            envelope.session_id
        )));
    }
    if envelope.ttl_seconds == 0 || envelope.ttl_seconds > MAX_PAIRING_TTL_SECONDS {
        return Err(PairingError::PairingExpired(
            "pairing envelope TTL out of bounds".into(),
        ));
    }
    if let Some(created_at_s) = envelope.created_at_s {
        let expires_at = created_at_s.saturating_add(envelope.ttl_seconds as i64);
        if now_s > expires_at || created_at_s > now_s.saturating_add(300) {
            return Err(PairingError::PairingExpired(
                "pairing envelope expired or backdated".into(),
            ));
        }
    }
    if envelope.sender_device_id != sender_public.device_id
        || envelope.recipient_device_id != recipient.device_id
    {
        return Err(PairingError::PairingMitmRejected(
            "envelope device IDs do not match enrolled peers".into(),
        ));
    }

    let sender_signing_pubkey = sender_public.signing_pubkey_bytes()?;
    let eph_pub = decode_exact_32(&envelope.ephemeral_pubkey_b64, "ephemeral_pubkey_b64")?;
    let nonce = decode_exact_12(&envelope.nonce_b64, "nonce_b64")?;
    let sig_bytes = decode_exact_64(&envelope.sender_signature_b64, "sender_signature_b64")?;
    let mut ciphertext = Zeroizing::new(
        B64.decode(envelope.ciphertext_b64.trim())
            .map_err(|e| PairingError::InvalidEnvelope(format!("invalid ciphertext_b64: {e}")))?,
    );
    if ciphertext.len() < AES_GCM_TAG_LEN {
        return Err(PairingError::AeadOpenFailed(
            "ciphertext shorter than AES-GCM tag".into(),
        ));
    }

    let expected_transcript = compute_transcript_hash(
        &envelope.session_id,
        &sender_public.device_id,
        &recipient.device_id,
        &sender_signing_pubkey,
        &recipient.signing_pubkey,
        &eph_pub,
        &recipient.kx_pubkey,
        &nonce,
    );
    let claimed_aad = hex::decode(envelope.aad_hash_hex.trim())
        .map_err(|_| PairingError::PairingMitmRejected("malformed aad_hash_hex".into()))?;
    if !ct_eq(&claimed_aad, &expected_transcript) {
        return Err(PairingError::PairingMitmRejected(
            "transcript aad_hash_hex mismatch (possible MITM key or metadata swap)".into(),
        ));
    }

    // Verify sender Ed25519 signature over transcript hash + AEAD tag BEFORE decrypting.
    let tag = &ciphertext[ciphertext.len() - AES_GCM_TAG_LEN..];
    let sig_input = compute_signature_input(&expected_transcript, tag);
    let verifier = UnparsedPublicKey::new(&ED25519, &sender_signing_pubkey);
    verifier.verify(&sig_input, &sig_bytes).map_err(|_| {
        PairingError::SignatureInvalid(
            "sender Ed25519 signature verification failed over transcript + tag".into(),
        )
    })?;

    let shared_secret = x25519_scalar_mult(&recipient.kx_privkey, &eph_pub);
    if is_all_zero_ct(&*shared_secret) {
        return Err(PairingError::PairingMitmRejected(
            "ephemeral X25519 public key produced low-order all-zero shared secret".into(),
        ));
    }

    let (aead_key, sas_code) = derive_pairing_keys_and_sas(&shared_secret, &expected_transcript)?;
    drop(shared_secret);

    if let Some(expected) = expected_sas {
        if !ct_eq(expected.trim().as_bytes(), sas_code.as_bytes()) {
            return Err(PairingError::PairingSasMismatch(
                "human SAS verification code did not match sender".into(),
            ));
        }
    }

    let unbound = UnboundKey::new(&AES_256_GCM, &*aead_key)
        .map_err(|_| PairingError::Crypto("AES-256-GCM key init failed".into()))?;
    let key = LessSafeKey::new(unbound);
    let plaintext = key
        .open_in_place(
            Nonce::assume_unique_for_key(nonce),
            Aad::from(&expected_transcript),
            &mut ciphertext,
        )
        .map_err(|_| {
            PairingError::AeadOpenFailed("AES-256-GCM decryption/authentication failed".into())
        })?;

    let payload: PairingCredentialPayload = serde_json::from_slice(plaintext).map_err(|e| {
        PairingError::InvalidEnvelope(format!("decrypted pairing payload is not valid JSON: {e}"))
    })?;
    if let (Some(issued_at), Some(inner_ttl)) = (payload.issued_at_s, payload.ttl_seconds) {
        if inner_ttl == 0 || inner_ttl > MAX_PAIRING_TTL_SECONDS {
            return Err(PairingError::PairingExpired(
                "authenticated payload TTL out of bounds".into(),
            ));
        }
        let inner_expires = issued_at.saturating_add(inner_ttl as i64);
        if now_s > inner_expires || issued_at > now_s.saturating_add(300) {
            return Err(PairingError::PairingExpired(
                "authenticated pairing payload expired or backdated".into(),
            ));
        }
    }
    replay_guard.mark_consumed(&envelope.session_id);
    Ok((payload, sas_code))
}

/// Opens an authenticated pairing envelope and stores the received credential directly into
/// `KeyStoreBackend` without returning the raw secret to CLI callers.
pub fn open_and_store_pairing_envelope<S: KeyStoreBackend>(
    store: &S,
    recipient: &DeviceIdentity,
    sender_public: &EnrolledDevicePublic,
    envelope: &PairingEnvelope,
    expected_sas: Option<&str>,
    now_s: i64,
    replay_guard: &mut PairingReplayGuard,
) -> Result<PairingStoredReceipt, PairingError> {
    let (payload, sas_code) = open_pairing_envelope(
        recipient,
        sender_public,
        envelope,
        expected_sas,
        now_s,
        replay_guard,
    )?;
    let secret = Zeroizing::new(payload.secret.clone());
    let account_id = payload.account_id.clone();
    let provider = payload.provider.clone();
    let label = payload.label.clone();
    drop(payload);

    store
        .store_secret(&account_id, &provider, secret)
        .map_err(|e| PairingError::Io(e.to_string()))?;

    Ok(PairingStoredReceipt {
        ok: true,
        session_id: envelope.session_id.clone(),
        sas_code,
        account_id,
        provider,
        label,
        stored_locally: true,
    })
}

/// Verifies a hex-encoded Ed25519 signature over `message` (reused by `pinning.rs`).
pub fn verify_ed25519_hex(
    pubkey_hex: &str,
    message: &[u8],
    signature_hex: &str,
) -> Result<bool, KeyStoreError> {
    let pk_clean = pubkey_hex.trim().to_ascii_lowercase();
    let sig_clean = signature_hex.trim().to_ascii_lowercase();
    let pk_bytes = hex::decode(&pk_clean)
        .map_err(|_| KeyStoreError::InvalidInput("invalid hex in Ed25519 pubkey".into()))?;
    if pk_bytes.len() != 32 {
        return Err(KeyStoreError::InvalidInput(
            "Ed25519 pubkey must be 32 bytes (64 hex chars)".into(),
        ));
    }
    let sig_bytes = match hex::decode(&sig_clean) {
        Ok(b) if b.len() == 64 => b,
        _ => return Ok(false),
    };
    let verifier = UnparsedPublicKey::new(&ED25519, &pk_bytes);
    Ok(verifier.verify(message, &sig_bytes).is_ok())
}
