// Prompt: prompts/cli/key-helper-store.prompt.md

//! Ciphertext-only encrypted device pairing client matching the `/v1/pairing` wire contract.
//!
//! Security & zero-export guarantees:
//! - NO public API ever returns raw decrypted credential secrets: `PairingCredentialPayload`,
//!   `seal_pairing_envelope`, and `open_pairing_envelope` are strictly `pub(crate)`.
//!   External callers may ONLY use `seal_account_for_pairing` (reading inside the local keystore)
//!   and `open_and_store_pairing_envelope` (writing decrypted credentials directly into the local
//!   keystore and returning only non-secret `PairingStoredReceipt`).
//! - `device_id` is strictly validated (`1..=128` ASCII `[A-Za-z0-9_-]`) to prevent path traversal.
//! - Local device private keys are encrypted at rest (`pdd.device-identity.v1` AES-256-GCM, `0600`,
//!   `O_NOFOLLOW`) and wiped via `zeroize::Zeroizing` / `Drop` in RAM.
//! - Peer public keys are resolved strictly from `TrustedPeerRegistry` (`trusted-peers.json`,
//!   `0600`), never from untrusted CLI flags.
//! - Authenticated `payer_kind`, `issued_at_s`, and `ttl_seconds` (`== envelope.ttl_seconds`) are
//!   sealed inside the AEAD payload and enforced on open.
//! - Constant-time equality uses `ring::constant_time::verify_slices_are_equal`.
//! - Advisory file locking (`lock_pairing_replay_guard`) serializes replay check -> store -> save.

use crate::offline::PayerKind;
use crate::store::{
    assert_not_symlink, decrypt_private_blob, derive_container_key, encrypt_private_blob,
    read_private_file_nofollow, InternalSecretConsumer, KeyStoreBackend, KeyStoreError,
    LocalKeyStore, Platform,
};
use base64::engine::general_purpose::STANDARD as B64;
use base64::Engine as _;
use pdd_infra::fs_safe::{
    assert_safe_private_dir, create_private_dir_atomic, open_options_mode, open_options_nofollow,
    write_atomic_private,
};
use ring::aead::{Aad, LessSafeKey, Nonce, UnboundKey, AES_256_GCM};
#[allow(deprecated)]
use ring::constant_time::verify_slices_are_equal;
use ring::hkdf::{KeyType, Prk, Salt, HKDF_SHA256};
use ring::rand::{SecureRandom, SystemRandom};
use ring::signature::{Ed25519KeyPair, KeyPair, UnparsedPublicKey, ED25519};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs::{File, OpenOptions};
use std::path::Path;
use zeroize::{Zeroize, Zeroizing};

pub const PAIRING_DOMAIN_V1: &[u8] = b"pdd-pairing-v1";
pub const PAIRING_HKDF_INFO_V1: &[u8] = b"pdd-pairing-v1-keys";
pub const PAIRING_SIG_DOMAIN_V1: &[u8] = b"pdd-pairing-v1-sig";
pub const DEVICE_IDENTITY_SCHEMA_V1: &str = "pdd.device-identity.v1";
pub const MAX_PAIRING_TTL_SECONDS: u64 = 3600;
pub const MAX_DEVICE_ID_LEN: usize = 128;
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

#[allow(deprecated)]
fn is_all_zero_ct(bytes: &[u8]) -> bool {
    verify_slices_are_equal(bytes, &[0u8; 32]).is_ok()
}

#[allow(deprecated)]
fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    verify_slices_are_equal(a, b).is_ok()
}

// ============================================================================
// Device ID Validation, Identity, and Trusted Peer Registry
// ============================================================================

/// Validates `device_id`: `1..=128` ASCII characters strictly in `[A-Za-z0-9_-]`.
/// Unconditionally rejects path separators, `..`, NUL, whitespace, and oversized IDs.
pub fn validate_device_id(device_id: &str) -> Result<(), PairingError> {
    if device_id.is_empty()
        || device_id.len() > MAX_DEVICE_ID_LEN
        || !device_id
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_')
    {
        return Err(PairingError::InvalidDeviceId(format!(
            "device_id must be 1..={MAX_DEVICE_ID_LEN} ASCII alphanumeric, '-', or '_' characters"
        )));
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnrolledDevicePublic {
    pub device_id: String,
    pub label: String,
    pub platform: Platform,
    pub signing_pubkey_b64: String,
    pub kx_pubkey_b64: String,
}

impl EnrolledDevicePublic {
    pub fn validate(&self) -> Result<(), PairingError> {
        validate_device_id(&self.device_id)?;
        let _ = self.signing_pubkey_bytes()?;
        let _ = self.kx_pubkey_bytes()?;
        Ok(())
    }

    pub fn signing_pubkey_bytes(&self) -> Result<[u8; 32], PairingError> {
        decode_exact_32_public(&self.signing_pubkey_b64, "signing_pubkey_b64")
    }

    pub fn kx_pubkey_bytes(&self) -> Result<[u8; 32], PairingError> {
        decode_exact_32_public(&self.kx_pubkey_b64, "kx_pubkey_b64")
    }
}

/// Local atomic `0600` registry of explicitly trusted enrolled peer devices.
/// `pair-seal` and `pair-open` resolve peer keys strictly from this local registry.
#[derive(Debug, Default, Clone, Serialize, Deserialize)]
pub struct TrustedPeerRegistry {
    peers: BTreeMap<String, EnrolledDevicePublic>,
}

impl TrustedPeerRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn load(home: &Path) -> Result<Self, PairingError> {
        let path = home.join("trusted-peers.json");
        let Some(bytes) =
            read_private_file_nofollow(&path).map_err(|e| PairingError::Io(e.to_string()))?
        else {
            return Ok(Self::new());
        };
        serde_json::from_slice(&bytes)
            .map_err(|e| PairingError::Io(format!("parse trusted peers failed: {e}")))
    }

    pub fn save(&self, home: &Path) -> Result<(), PairingError> {
        assert_not_symlink(home).map_err(|e| PairingError::Io(e.to_string()))?;
        assert_safe_private_dir(home, true, None, "key-helper trusted peers")
            .map_err(|e| PairingError::Io(format!("unsafe private dir: {e}")))?;
        let path = home.join("trusted-peers.json");
        assert_not_symlink(&path).map_err(|e| PairingError::Io(e.to_string()))?;
        let data = serde_json::to_vec_pretty(self)
            .map_err(|e| PairingError::Io(format!("serialize trusted peers failed: {e}")))?;
        write_atomic_private(&path, &data, 0o700, 0o600)
            .map_err(|e| PairingError::Io(format!("write trusted peers failed: {e}")))
    }

    pub fn trust(&mut self, peer: EnrolledDevicePublic) -> Result<(), PairingError> {
        peer.validate()?;
        self.peers.insert(peer.device_id.clone(), peer);
        Ok(())
    }

    pub fn get_trusted_recipient(
        &self,
        device_id: &str,
    ) -> Result<&EnrolledDevicePublic, PairingError> {
        validate_device_id(device_id)?;
        self.peers.get(device_id).ok_or_else(|| {
            PairingError::RecipientNotTrusted(format!(
                "recipient device '{device_id}' is not in local trusted peer registry"
            ))
        })
    }

    pub fn get_trusted_sender(
        &self,
        device_id: &str,
    ) -> Result<&EnrolledDevicePublic, PairingError> {
        validate_device_id(device_id)?;
        self.peers.get(device_id).ok_or_else(|| {
            PairingError::SenderNotTrusted(format!(
                "sender device '{device_id}' is not in local trusted peer registry"
            ))
        })
    }
}

/// Local device identity whose private keys stay strictly inside encrypted local custody
/// (zeroized on drop).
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
        let device_id = device_id.into();
        validate_device_id(&device_id)?;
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
        let device_id = device_id.into();
        validate_device_id(&device_id)?;
        let kp = Ed25519KeyPair::from_seed_unchecked(signing_seed.as_slice())
            .map_err(|_| PairingError::Crypto("invalid Ed25519 seed".into()))?;
        let mut signing_pubkey = [0u8; 32];
        signing_pubkey.copy_from_slice(kp.public_key().as_ref());
        let kx_pubkey = x25519_public_from_private(&kx_privkey);
        Ok(Self {
            device_id,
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
        let kp = Ed25519KeyPair::from_seed_unchecked(self.signing_seed.as_slice())
            .map_err(|_| PairingError::Crypto("invalid Ed25519 signing seed".into()))?;
        let sig = kp.sign(message);
        let mut out = [0u8; 64];
        out.copy_from_slice(sig.as_ref());
        Ok(out)
    }

    /// Persists device private key material encrypted at rest (`pdd.device-identity.v1`
    /// AES-256-GCM under the local keystore container key) with atomic `0600` writes.
    pub fn save_local(&self, home: &Path) -> Result<(), PairingError> {
        validate_device_id(&self.device_id)?;
        assert_not_symlink(home).map_err(|e| PairingError::Io(e.to_string()))?;
        assert_safe_private_dir(home, true, None, "key-helper device identity")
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
        let plain_bytes = Zeroizing::new(
            serde_json::to_vec(&stored)
                .map_err(|e| PairingError::Io(format!("serialize device identity failed: {e}")))?,
        );
        drop(stored);

        let key = derive_container_key(home, "device-identity", Some(&self.device_id))
            .map_err(|e| PairingError::Crypto(e.to_string()))?;
        let aad = format!("pdd-device-identity-v1:{}", self.device_id);
        let (nonce_b64, ciphertext_b64) =
            encrypt_private_blob(&key, aad.as_bytes(), plain_bytes.as_slice())
                .map_err(|e| PairingError::Crypto(e.to_string()))?;
        drop(plain_bytes);

        let sealed_file = SealedDeviceIdentityFile {
            schema_version: DEVICE_IDENTITY_SCHEMA_V1.to_string(),
            device_id: self.device_id.clone(),
            nonce_b64,
            ciphertext_b64,
        };
        let out_bytes = serde_json::to_vec_pretty(&sealed_file)
            .map_err(|e| PairingError::Io(format!("serialize sealed identity failed: {e}")))?;
        write_atomic_private(&path, &out_bytes, 0o700, 0o600)
            .map_err(|e| PairingError::Io(format!("write device identity failed: {e}")))
    }

    pub fn load_local(home: &Path, device_id: &str) -> Result<Self, PairingError> {
        validate_device_id(device_id)?;
        assert_not_symlink(home).map_err(|e| PairingError::Io(e.to_string()))?;
        let path = home.join(format!("device-{device_id}.key.json"));
        let raw_bytes = read_private_file_nofollow(&path)
            .map_err(|e| PairingError::Io(e.to_string()))?
            .ok_or_else(|| {
                PairingError::Io(format!("local device identity '{device_id}' not found"))
            })?;
        let sealed_file: SealedDeviceIdentityFile = serde_json::from_slice(&raw_bytes)
            .map_err(|e| PairingError::Io(format!("parse sealed device identity failed: {e}")))?;
        if sealed_file.schema_version != DEVICE_IDENTITY_SCHEMA_V1
            || sealed_file.device_id != device_id
        {
            return Err(PairingError::Io(
                "sealed device identity schema or device_id mismatch".into(),
            ));
        }
        let key = derive_container_key(home, "device-identity", Some(device_id))
            .map_err(|e| PairingError::Crypto(e.to_string()))?;
        let aad = format!("pdd-device-identity-v1:{device_id}");
        let plain_bytes = decrypt_private_blob(
            &key,
            aad.as_bytes(),
            &sealed_file.nonce_b64,
            &sealed_file.ciphertext_b64,
        )
        .map_err(|e| PairingError::Crypto(e.to_string()))?;
        let stored: StoredDeviceIdentity = serde_json::from_slice(&plain_bytes).map_err(|e| {
            PairingError::Io(format!("parse decrypted device identity failed: {e}"))
        })?;
        drop(plain_bytes);
        let signing_seed = decode_exact_32_secret(&stored.signing_seed_b64, "signing_seed")?;
        let kx_privkey = decode_exact_32_secret(&stored.kx_privkey_b64, "kx_privkey")?;
        let dev_id = stored.device_id.clone();
        let label = stored.label.clone();
        let platform = stored.platform;
        drop(stored);
        Self::from_seeds(dev_id, label, platform, signing_seed, kx_privkey)
    }
}

#[derive(Serialize, Deserialize)]
struct SealedDeviceIdentityFile {
    schema_version: String,
    device_id: String,
    nonce_b64: String,
    ciphertext_b64: String,
}

#[derive(Serialize, Deserialize)]
struct StoredDeviceIdentity {
    device_id: String,
    label: String,
    platform: Platform,
    signing_seed_b64: String,
    kx_privkey_b64: String,
}

impl Drop for StoredDeviceIdentity {
    fn drop(&mut self) {
        self.signing_seed_b64.zeroize();
        self.kx_privkey_b64.zeroize();
    }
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

/// Internal-only plaintext structured credential payload encrypted INSIDE
/// `PairingEnvelope.ciphertext_b64`. Strictly `pub(crate)`, redacts `secret` in `Debug`,
/// and zeroizes `secret` on drop.
#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct PairingCredentialPayload {
    pub(crate) account_id: String,
    pub(crate) provider: String,
    pub(crate) label: String,
    pub(crate) payer_kind: PayerKind,
    pub(crate) secret: String,
    pub(crate) issued_at_s: i64,
    pub(crate) ttl_seconds: u64,
}

impl Drop for PairingCredentialPayload {
    fn drop(&mut self) {
        self.secret.zeroize();
    }
}

impl fmt::Debug for PairingCredentialPayload {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PairingCredentialPayload")
            .field("account_id", &self.account_id)
            .field("provider", &self.provider)
            .field("label", &self.label)
            .field("payer_kind", &self.payer_kind)
            .field("secret", &"[REDACTED]")
            .field("issued_at_s", &self.issued_at_s)
            .field("ttl_seconds", &self.ttl_seconds)
            .finish()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SealedPairing {
    pub envelope: PairingEnvelope,
    pub sas_code: String,
}

/// Non-secret receipt returned when a pairing envelope is authenticated and stored locally.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PairingStoredReceipt {
    pub ok: bool,
    pub session_id: String,
    pub sas_code: String,
    pub account_id: String,
    pub provider: String,
    pub label: String,
    pub payer_kind: PayerKind,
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
    RecipientNotTrusted(String),
    SenderNotTrusted(String),
    InvalidDeviceId(String),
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
            Self::RecipientNotTrusted(_) => "recipient_not_trusted",
            Self::SenderNotTrusted(_) => "sender_not_trusted",
            Self::InvalidDeviceId(_) => "invalid_device_id",
            Self::InvalidEnvelope(_) => "invalid_envelope",
            Self::Crypto(_) => "pairing_crypto_error",
            Self::Io(_) => "pairing_io_error",
        }
    }
}

impl fmt::Display for PairingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PairingMitmRejected(m)
            | Self::SignatureInvalid(m)
            | Self::AeadOpenFailed(m)
            | Self::PairingReplayRejected(m)
            | Self::PairingExpired(m)
            | Self::PairingSasMismatch(m)
            | Self::RecipientNotTrusted(m)
            | Self::SenderNotTrusted(m)
            | Self::InvalidDeviceId(m)
            | Self::InvalidEnvelope(m)
            | Self::Crypto(m)
            | Self::Io(m) => write!(f, "{}: {}", self.code(), m),
        }
    }
}

impl std::error::Error for PairingError {}

/// Acquires an exclusive advisory lock on `<home>/pairing-consumed.lock` (`0600`, `O_NOFOLLOW`)
/// to serialize concurrent `pair-open` replay check -> store -> save cycles.
pub fn lock_pairing_replay_guard(home: &Path) -> Result<File, PairingError> {
    assert_not_symlink(home).map_err(|e| PairingError::Io(e.to_string()))?;
    create_private_dir_atomic(home, true)
        .map_err(|e| PairingError::Io(format!("create private dir failed: {e}")))?;
    assert_safe_private_dir(home, true, None, "key-helper pairing lock")
        .map_err(|e| PairingError::Io(format!("unsafe private dir: {e}")))?;
    let lock_path = home.join("pairing-consumed.lock");
    assert_not_symlink(&lock_path).map_err(|e| PairingError::Io(e.to_string()))?;
    let mut opts = OpenOptions::new();
    opts.read(true).write(true).create(true).truncate(false);
    open_options_mode(&mut opts, 0o600);
    open_options_nofollow(&mut opts);
    let lock = opts
        .open(&lock_path)
        .map_err(|e| PairingError::Io(format!("open pairing replay lock failed: {e}")))?;
    if !lock
        .metadata()
        .map_err(|e| PairingError::Io(format!("stat pairing lock failed: {e}")))?
        .is_file()
    {
        return Err(PairingError::Io(
            "pairing replay lock must be a regular file".into(),
        ));
    }
    lock.lock()
        .map_err(|e| PairingError::Io(format!("lock pairing replay guard failed: {e}")))?;
    Ok(lock)
}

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
        let Some(bytes) =
            read_private_file_nofollow(path).map_err(|e| PairingError::Io(e.to_string()))?
        else {
            return Ok(Self::new());
        };
        serde_json::from_slice(&bytes)
            .map_err(|e| PairingError::Io(format!("parse replay guard failed: {e}")))
    }

    pub fn save(&self, path: &Path) -> Result<(), PairingError> {
        if let Some(parent) = path.parent() {
            assert_not_symlink(parent).map_err(|e| PairingError::Io(e.to_string()))?;
            assert_safe_private_dir(parent, true, None, "key-helper pairing guard")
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

fn decode_exact_32_public(b64: &str, field: &str) -> Result<[u8; 32], PairingError> {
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

fn decode_exact_32_secret(b64: &str, field: &str) -> Result<Zeroizing<[u8; 32]>, PairingError> {
    let bytes =
        Zeroizing::new(B64.decode(b64.trim()).map_err(|e| {
            PairingError::InvalidEnvelope(format!("invalid base64 in {field}: {e}"))
        })?);
    if bytes.len() != 32 {
        return Err(PairingError::InvalidEnvelope(format!(
            "{field} must be 32 bytes, got {}",
            bytes.len()
        )));
    }
    let mut out = Zeroizing::new([0u8; 32]);
    out.copy_from_slice(bytes.as_slice());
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

/// Internal-only sealing primitive.
pub(crate) fn seal_pairing_envelope(
    sender: &DeviceIdentity,
    recipient_public: &EnrolledDevicePublic,
    session_id: &str,
    payload: &PairingCredentialPayload,
    ttl_seconds: u64,
    now_s: i64,
) -> Result<SealedPairing, PairingError> {
    if session_id.trim().is_empty() {
        return Err(PairingError::InvalidEnvelope(
            "session_id must be non-empty".into(),
        ));
    }
    validate_device_id(&sender.device_id)?;
    recipient_public.validate()?;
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
    if is_all_zero_ct(shared_secret.as_slice()) {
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
    sealed_payload.issued_at_s = now_s;
    sealed_payload.ttl_seconds = ttl_seconds;
    let mut plaintext = Zeroizing::new(
        serde_json::to_vec(&sealed_payload)
            .map_err(|e| PairingError::Crypto(format!("serialize payload failed: {e}")))?,
    );
    drop(sealed_payload);

    let unbound = UnboundKey::new(&AES_256_GCM, aead_key.as_slice())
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
        ciphertext_b64: B64.encode(plaintext.as_slice()),
        aad_hash_hex: hex::encode(transcript_hash),
        sender_signature_b64: B64.encode(signature),
        ttl_seconds,
        created_at_s: Some(now_s),
    };

    Ok(SealedPairing { envelope, sas_code })
}

/// Parameters for sealing an account directly from `LocalKeyStore` without exposing raw secrets.
pub struct SealAccountRequest<'a> {
    pub sender: &'a DeviceIdentity,
    pub recipient_public: &'a EnrolledDevicePublic,
    pub session_id: &'a str,
    pub account_id: &'a str,
    pub provider: &'a str,
    pub label: &'a str,
    pub payer_kind: PayerKind,
    pub ttl_seconds: u64,
    pub now_s: i64,
}

/// Public zero-export pairing seal API: reads the credential strictly inside `LocalKeyStore`,
/// seals it into a ciphertext-only `PairingEnvelope` (binding authenticated `payer_kind`,
/// `issued_at_s`, and `ttl_seconds`), and wipes all temporary plaintext buffers before returning.
pub fn seal_account_for_pairing(
    store: &LocalKeyStore,
    req: &SealAccountRequest<'_>,
) -> Result<SealedPairing, PairingError> {
    let mut sealed_opt: Option<Result<SealedPairing, PairingError>> = None;
    store
        .with_secret_for_internal_use(req.account_id, &mut |secret| {
            let payload = PairingCredentialPayload {
                account_id: req.account_id.to_string(),
                provider: req.provider.to_string(),
                label: req.label.to_string(),
                payer_kind: req.payer_kind,
                secret: secret.to_string(),
                issued_at_s: req.now_s,
                ttl_seconds: req.ttl_seconds,
            };
            sealed_opt = Some(seal_pairing_envelope(
                req.sender,
                req.recipient_public,
                req.session_id,
                &payload,
                req.ttl_seconds,
                req.now_s,
            ));
            Ok(())
        })
        .map_err(|e| PairingError::Io(e.to_string()))?;
    sealed_opt.unwrap_or_else(|| {
        Err(PairingError::Crypto(
            "internal seal closure did not run".into(),
        ))
    })
}

/// Internal-only decryption & authentication routine (NEVER exposed publicly so raw credentials
/// cannot be extracted outside `open_and_store_pairing_envelope`).
pub(crate) fn open_pairing_envelope(
    recipient: &DeviceIdentity,
    sender_public: &EnrolledDevicePublic,
    envelope: &PairingEnvelope,
    expected_sas: Option<&str>,
    now_s: i64,
    replay_guard: &mut PairingReplayGuard,
) -> Result<(PairingCredentialPayload, String), PairingError> {
    if envelope.session_id.trim().is_empty() {
        return Err(PairingError::InvalidEnvelope(
            "session_id must be non-empty".into(),
        ));
    }
    validate_device_id(&recipient.device_id)?;
    sender_public.validate()?;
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
    let eph_pub = decode_exact_32_public(&envelope.ephemeral_pubkey_b64, "ephemeral_pubkey_b64")?;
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
    if is_all_zero_ct(shared_secret.as_slice()) {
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

    let unbound = UnboundKey::new(&AES_256_GCM, aead_key.as_slice())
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

    // Strict authenticated inner TTL + expiry verification (outer TTL inflation or stripped
    // `created_at_s` can never bypass authenticated inner timestamps).
    if payload.ttl_seconds == 0
        || payload.ttl_seconds > MAX_PAIRING_TTL_SECONDS
        || payload.ttl_seconds != envelope.ttl_seconds
    {
        return Err(PairingError::PairingExpired(
            "authenticated payload TTL missing, out of bounds, or mismatched with envelope".into(),
        ));
    }
    let inner_expires = payload
        .issued_at_s
        .saturating_add(payload.ttl_seconds as i64);
    if now_s > inner_expires || payload.issued_at_s > now_s.saturating_add(300) {
        return Err(PairingError::PairingExpired(
            "authenticated pairing payload expired or backdated".into(),
        ));
    }

    replay_guard.mark_consumed(&envelope.session_id);
    Ok((payload, sas_code))
}

/// Public zero-export pairing open API: authenticates and decrypts `envelope`, stores the
/// received credential directly into `KeyStoreBackend` (preserving authenticated `payer_kind`),
/// zeroizes all decrypted plaintext immediately, and returns only non-secret metadata.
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
    let payer_kind = payload.payer_kind;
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
        payer_kind,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pairing_payload_debug_redacts_secret() {
        let p = PairingCredentialPayload {
            account_id: "acc-1".into(),
            provider: "codex".into(),
            label: "main".into(),
            payer_kind: PayerKind::PaidApi,
            secret: "SUPER_SECRET_NEVER_PRINT_1234".into(),
            issued_at_s: 1_798_632_000,
            ttl_seconds: 300,
        };
        let dbg = format!("{p:?}");
        assert!(dbg.contains("[REDACTED]"));
        assert!(!dbg.contains("SUPER_SECRET_NEVER_PRINT_1234"));
    }
}
