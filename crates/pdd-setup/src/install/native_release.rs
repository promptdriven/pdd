// Prompt: prompts/cli/cli-update.prompt.md

use super::activation::{newer, owned, version_matches};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::fs;
use std::io::Read;
use std::io::Write;
use std::path::Path;
use std::time::Duration;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NativeReleaseAsset {
    pub name: String,
    pub url: String,
    pub sha256: Option<String>,
    pub is_direct_binary: bool,
}

pub(super) fn trusted(url: &url::Url) -> bool {
    url.scheme() == "https"
        && url.username().is_empty()
        && url.password().is_none()
        && url.port().is_none()
        && match url.host_str() {
            Some("github.com") => url
                .path()
                .starts_with("/promptdriven/pdd/releases/download/"),
            Some("objects.githubusercontent.com" | "release-assets.githubusercontent.com") => true,
            _ => false,
        }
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
        let Ok(parsed) = url::Url::parse(url) else {
            continue;
        };
        let parts: Vec<_> = parsed.path().split('/').collect();
        if !trusted(&parsed)
            || parsed.host_str() != Some("github.com")
            || parts.len() != 7
            || parts[6] != name
            || release.get("tag_name").is_some_and(|tag| tag != parts[5])
        {
            continue;
        }
        let sha256 = asset
            .get("digest")
            .and_then(Value::as_str)
            .and_then(parse_sha256_digest);
        let stem = lower.strip_suffix(".exe").unwrap_or(&lower);
        let is_direct_binary = os_tokens.iter().any(|os| {
            arch_tokens.iter().any(|arch| {
                let base = format!("pdd-{os}-{arch}");
                stem == base
                    || (*os == "linux"
                        && (stem == format!("{base}-musl") || stem == format!("{base}-gnu")))
            })
        }) && (!lower.ends_with(".exe") || os == "windows");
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

fn platform_executable(bytes: &[u8]) -> bool {
    if bytes.len() < 64 {
        return false;
    }
    let arm = cfg!(target_arch = "aarch64");
    match std::env::consts::OS {
        "linux" => {
            bytes.starts_with(b"\x7fELF\x02\x01")
                && matches!(bytes[16..18], [2 | 3, 0])
                && bytes[18..20] == [if arm { 183 } else { 62 }, 0]
        }
        "macos" => {
            bytes.starts_with(&[0xcf, 0xfa, 0xed, 0xfe])
                && bytes[4..8] == [if arm { 12 } else { 7 }, 0, 0, 1]
                && bytes[12..16] == [2, 0, 0, 0]
        }
        "windows" => {
            let offset = u32::from_le_bytes(bytes[60..64].try_into().unwrap()) as usize;
            bytes.starts_with(b"MZ")
                && bytes
                    .get(offset..)
                    .is_some_and(|pe| pe.starts_with(b"PE\0\0\x64\x86"))
        }
        _ => false,
    }
}

pub(super) fn replace_verified(
    target: &Path,
    bytes: &[u8],
    expected: &str,
    current: &str,
    next: &str,
    probe: impl Fn(&Path, &str) -> bool,
) -> Result<(), String> {
    if !newer(next, current)
        || !platform_executable(bytes)
        || expected.len() != 64
        || !hex::encode(Sha256::digest(bytes)).eq_ignore_ascii_case(expected)
    {
        return Err("invalid executable, version or SHA-256 mismatch".into());
    }
    let parent = target.parent().ok_or("missing binary directory")?;
    let before = fs::symlink_metadata(target).map_err(|e| e.to_string())?;
    if !owned(target) || !owned(parent) || !before.is_file() {
        return Err("unsafe binary ownership".into());
    }
    let stage = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
    let staged = stage
        .path()
        .join(target.file_name().ok_or("invalid target")?);
    {
        let mut file = fs::File::create_new(&staged).map_err(|e| e.to_string())?;
        file.write_all(bytes)
            .and_then(|_| file.set_permissions(before.permissions()))
            .and_then(|_| file.sync_all())
            .map_err(|e| e.to_string())?;
    }
    if !probe(&staged, next)
        || !probe(target, current)
        || !owned(target)
        || !owned(parent)
        || !owned(&staged)
        || fs::read(&staged).map_err(|e| e.to_string())? != bytes
    {
        return Err("installed or staged executable changed".into());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let after = fs::symlink_metadata(target).map_err(|e| e.to_string())?;
        if (
            before.dev(),
            before.ino(),
            before.mode(),
            before.ctime(),
            before.ctime_nsec(),
        ) != (
            after.dev(),
            after.ino(),
            after.mode(),
            after.ctime(),
            after.ctime_nsec(),
        ) {
            return Err("installation changed".into());
        }
    }
    fs::rename(staged, target).map_err(|e| e.to_string())
}

pub(crate) fn download_and_replace_native_binary(
    asset: &NativeReleaseAsset,
    target_bin: &Path,
    current: &str,
    next: &str,
) -> Result<(), String> {
    const MAX_BINARY_BYTES: u64 = 128 * 1024 * 1024;
    let Some(expected_sha256) = asset.sha256.as_deref() else {
        return Err("release asset has no SHA-256 digest".to_string());
    };
    if !asset.is_direct_binary || !url::Url::parse(&asset.url).is_ok_and(|u| trusted(&u)) {
        return Err("refusing untrusted release asset URL".to_string());
    }
    let client = reqwest::blocking::Client::builder()
        .redirect(reqwest::redirect::Policy::custom(|attempt| {
            if attempt.previous().len() < 5 && trusted(attempt.url()) {
                attempt.follow()
            } else {
                attempt.stop()
            }
        }))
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
    replace_verified(
        target_bin,
        &bytes,
        expected_sha256,
        current,
        next,
        version_matches,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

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
}
