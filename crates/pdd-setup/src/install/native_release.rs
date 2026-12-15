// Prompt: prompts/cli/cli-update.prompt.md

use super::kind::is_native_binary_magic;
use pdd_infra::fs_safe::write_atomic_private;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::Duration;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeReleaseAsset {
    pub name: String,
    pub url: String,
    pub sha256: Option<String>,
    pub is_direct_binary: bool,
}

fn is_trusted_release_download_url(url: &str) -> bool {
    url.starts_with("https://github.com/promptdriven/pdd/")
        || url.starts_with("https://objects.githubusercontent.com/")
        || url.starts_with("https://release-assets.githubusercontent.com/")
}

fn parse_sha256_digest(raw: &str) -> Option<String> {
    let trimmed = raw.trim();
    let hex_part = trimmed.strip_prefix("sha256:").unwrap_or(trimmed);
    if hex_part.len() == 64 && hex_part.bytes().all(|b| b.is_ascii_hexdigit()) {
        Some(hex_part.to_ascii_lowercase())
    } else {
        None
    }
}

pub fn find_native_release_asset(
    release: &Value,
    os: &str,
    arch: &str,
) -> Option<NativeReleaseAsset> {
    let assets = release.get("assets")?.as_array()?;
    let os_tokens: &[&str] = match os {
        "macos" | "darwin" => &["macos", "darwin", "apple"],
        "linux" => &["linux"],
        "windows" => &["windows", "win32", "win64"],
        _ => return None,
    };
    let arch_tokens: &[&str] = match arch {
        "aarch64" | "arm64" => &["aarch64", "arm64"],
        "x86_64" | "amd64" => &["x86_64", "amd64", "x64"],
        _ => return None,
    };

    let mut fallback_archive: Option<NativeReleaseAsset> = None;
    for asset in assets {
        let Some(name) = asset.get("name").and_then(Value::as_str) else {
            continue;
        };
        let lower = name.to_ascii_lowercase();
        if !lower.starts_with("pdd")
            || pdd_infra::native_binaries::WRAPPER_BINARIES
                .iter()
                .any(|wrapper| lower.starts_with(wrapper))
            || lower.ends_with(".sha256")
            || lower.ends_with(".sig")
            || lower.ends_with(".asc")
            || lower.ends_with(".txt")
            || lower.ends_with(".json")
        {
            continue;
        }
        if !os_tokens.iter().any(|t| lower.contains(t))
            || !arch_tokens.iter().any(|t| lower.contains(t))
        {
            continue;
        }
        let Some(url) = asset.get("browser_download_url").and_then(Value::as_str) else {
            continue;
        };
        if !is_trusted_release_download_url(url) {
            continue;
        }
        let sha256 = asset
            .get("digest")
            .and_then(Value::as_str)
            .and_then(parse_sha256_digest);
        let is_direct_binary = !(lower.ends_with(".tar.gz")
            || lower.ends_with(".tgz")
            || lower.ends_with(".zip")
            || lower.ends_with(".tar.xz"));
        let candidate = NativeReleaseAsset {
            name: name.to_string(),
            url: url.to_string(),
            sha256,
            is_direct_binary,
        };
        if candidate.is_direct_binary && candidate.sha256.is_some() {
            return Some(candidate);
        }
        if fallback_archive.is_none() {
            fallback_archive = Some(candidate);
        }
    }
    fallback_archive
}

fn old_binary_backup_path(real_bin: &Path) -> PathBuf {
    let mut os = real_bin.as_os_str().to_os_string();
    os.push(".old");
    PathBuf::from(os)
}

fn replace_native_binary_bytes_with<F>(
    real_bin: &Path,
    bytes: &[u8],
    allow_rename_fallback: bool,
    mut write_fn: F,
) -> Result<(), String>
where
    F: FnMut(&Path, &[u8]) -> Result<(), String>,
{
    let old_path = old_binary_backup_path(real_bin);
    let _ = fs::remove_file(&old_path);
    match write_fn(real_bin, bytes) {
        Ok(()) => Ok(()),
        Err(first_err) if allow_rename_fallback && real_bin.exists() => {
            let _ = fs::remove_file(&old_path);
            fs::rename(real_bin, &old_path).map_err(|e| {
                format!(
                    "{first_err}; fallback rename to {} failed: {e}",
                    old_path.display()
                )
            })?;
            if let Err(write_err) = write_fn(real_bin, bytes) {
                let _ = fs::rename(&old_path, real_bin);
                return Err(write_err);
            }
            let _ = fs::remove_file(&old_path);
            Ok(())
        }
        Err(err) => Err(err),
    }
}

pub(crate) fn download_and_replace_native_binary(
    asset: &NativeReleaseAsset,
    target_bin: &Path,
) -> Result<(), String> {
    const MAX_BINARY_BYTES: u64 = 128 * 1024 * 1024;
    let Some(expected_sha256) = asset.sha256.as_deref() else {
        return Err("release asset has no SHA-256 digest".to_string());
    };
    if !is_trusted_release_download_url(&asset.url) {
        return Err("refusing untrusted release asset URL".to_string());
    }
    let client = reqwest::blocking::Client::builder()
        .timeout(Duration::from_secs(30))
        .build()
        .map_err(|e| e.to_string())?;
    let resp = client
        .get(&asset.url)
        .header("Accept", "application/octet-stream")
        .header("User-Agent", "pdd-cli")
        .send()
        .map_err(|e| e.to_string())?;
    if !resp.status().is_success() {
        return Err(format!("HTTP {}", resp.status().as_u16()));
    }
    let mut bytes = Vec::new();
    resp.take(MAX_BINARY_BYTES + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 > MAX_BINARY_BYTES {
        return Err("release asset exceeded size limit".to_string());
    }
    if bytes.len() < 4 || !is_native_binary_magic(&[bytes[0], bytes[1], bytes[2], bytes[3]]) {
        return Err("downloaded release asset is not a valid native executable".to_string());
    }
    let actual_sha256 = hex::encode(Sha256::digest(&bytes));
    if !actual_sha256.eq_ignore_ascii_case(expected_sha256) {
        return Err(format!(
            "SHA-256 mismatch (expected {expected_sha256}, got {actual_sha256})"
        ));
    }

    let real_bin = fs::canonicalize(target_bin).unwrap_or_else(|_| target_bin.to_path_buf());
    replace_native_binary_bytes_with(&real_bin, &bytes, cfg!(windows), |dst, data| {
        write_atomic_private(dst, data, 0o755, 0o755)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    #[test]
    fn native_update_skips_wrapper_assets_even_when_they_appear_first() {
        const DIGEST: &str =
            "sha256:0000000000000000000000000000000000000000000000000000000000000000";
        for wrapper in pdd_infra::native_binaries::WRAPPER_BINARIES {
            let asset = |name: &str| {
                serde_json::json!({
                    "name": name,
                    "browser_download_url": format!("https://github.com/promptdriven/pdd/releases/download/v0.2.2/{name}"),
                    "digest": DIGEST,
                })
            };
            let wrapper_assets = [
                asset(&format!("{wrapper}-linux-x64")),
                asset(&format!("{wrapper}-linux-x64.tar.gz")),
            ];
            let wrapper_only = serde_json::json!({ "assets": wrapper_assets });
            assert!(find_native_release_asset(&wrapper_only, "linux", "x86_64").is_none());

            let release = serde_json::json!({ "assets": [
                wrapper_assets[0],
                wrapper_assets[1],
                asset("pdd-linux-x64.tar.gz"),
                asset("pdd-linux-x64")
            ] });
            let selected = find_native_release_asset(&release, "linux", "x86_64").unwrap();
            assert_eq!(selected.name, "pdd-linux-x64");
            assert!(selected.is_direct_binary);
        }
    }

    #[test]
    fn windows_rename_fallback_moves_locked_exe_to_old_cleans_stale_and_rolls_back_on_error() {
        let tmp = tempfile::tempdir().unwrap();
        let exe = tmp.path().join("pdd.exe");
        let stale_old = old_binary_backup_path(&exe);
        assert_eq!(stale_old, tmp.path().join("pdd.exe.old"));
        fs::write(&exe, b"MZold").unwrap();
        fs::write(&stale_old, b"MZstale").unwrap();

        // Simulate Windows locked in-place overwrite: first write fails while target exists,
        // second write succeeds after current pdd.exe was renamed to pdd.exe.old.
        let calls = Cell::new(0);
        replace_native_binary_bytes_with(&exe, b"MZnew", true, |dst, data| {
            calls.set(calls.get() + 1);
            if calls.get() == 1 {
                assert!(dst.exists());
                return Err("sharing violation".to_string());
            }
            assert!(!dst.exists(), "locked target must be moved aside first");
            assert_eq!(fs::read(&stale_old).unwrap(), b"MZold");
            write_atomic_private(dst, data, 0o755, 0o755)
        })
        .unwrap();
        assert_eq!(calls.get(), 2);
        assert_eq!(fs::read(&exe).unwrap(), b"MZnew");
        assert!(
            !stale_old.exists(),
            "unlocked .old backup should be cleaned"
        );

        // If second write fails too, rollback restores original pdd.exe cleanly.
        let err = replace_native_binary_bytes_with(&exe, b"MZbroken", true, |_, _| {
            Err("disk full".to_string())
        })
        .unwrap_err();
        assert!(err.contains("disk full"), "{err}");
        assert_eq!(fs::read(&exe).unwrap(), b"MZnew");
        assert!(!stale_old.exists());
    }
}
