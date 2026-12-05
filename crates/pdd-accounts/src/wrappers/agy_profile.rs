// Prompt: prompts/cli/pdd-agy.prompt.md

use super::session::strip_pdd_env;
use pdd_infra::fs_safe::{create_private_dir_atomic, open_options_nofollow, write_atomic_private};
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, Metadata, OpenOptions};
use std::io::{self, Read};
use std::path::{Path, PathBuf};
#[cfg(target_os = "macos")]
use std::{ffi::CString, os::fd::AsRawFd, os::unix::ffi::OsStrExt, os::unix::fs::MetadataExt};

pub(crate) const TOKEN_PATH: &str = ".gemini/antigravity-cli/antigravity-oauth-token";
const ONBOARDING_PATH: &str = ".gemini/antigravity-cli/cache/onboarding.json";

const MIRRORED_PATHS: &[&str] = &[
    ".gemini/antigravity-cli/settings.json",
    ONBOARDING_PATH,
    ".gemini/antigravity-cli/mcp_config.json",
    ".gemini/antigravity-cli/skills",
    ".gemini/antigravity-cli/conversations",
    ".gemini/antigravity/mcp_config.json",
    ".gemini/antigravity/skills",
    ".gemini/antigravity/conversations",
    ".gemini/config/mcp_config.json",
    ".gemini/config/skills",
    ".gemini/skills",
];

pub(crate) fn isolated_agy_env(
    env: &BTreeMap<String, String>,
    home: &Path,
) -> BTreeMap<String, String> {
    let mut child = strip_pdd_env(env);
    child.retain(|key, _| {
        !key.starts_with("AGY_LLM_GATEWAY_")
            && !key.starts_with("BAICODE_")
            && !matches!(
                key.as_str(),
                "AGY_ADC_AUTH"
                    | "GEMINI_API_KEY"
                    | "GOOGLE_API_KEY"
                    | "GOOGLE_GEMINI_BASE_URL"
                    | "GOOGLE_VERTEX_BASE_URL"
                    | "GOOGLE_APPLICATION_CREDENTIALS"
                    | "GH_TOKEN"
                    | "GITHUB_TOKEN"
                    | "JETSKI_OAUTH_TOKEN"
                    | "AICODE_ENDPOINT_URL"
                    | "ANTIGRAVITY_APP_DATA_DIR"
                    | "ANTIGRAVITY_EXECUTABLE_DATA_DIR"
                    | "ANTIGRAVITY_SIDECAR_APP_DATA_DIR"
                    | "ANTIGRAVITY_CREDENTIAL_SCOPE"
                    | "GEMINI_HOME"
                    | "JETSKI_APP_DATA_DIR"
                    | "CLOUDSDK_CONFIG"
            )
    });
    child.insert("HOME".into(), home.to_string_lossy().into_owned());
    child.insert("USERPROFILE".into(), home.to_string_lossy().into_owned());
    for (key, folder) in [
        ("XDG_CONFIG_HOME", ".config"),
        ("XDG_CACHE_HOME", ".cache"),
        ("XDG_DATA_HOME", ".local/share"),
        ("XDG_STATE_HOME", ".local/state"),
    ] {
        child.insert(key.into(), home.join(folder).to_string_lossy().into_owned());
    }
    child.insert("AGY_CLI_FORCE_FILE_TOKEN_STORAGE".into(), "true".into());
    child
}

fn metadata(home: &Path, relative: &Path) -> io::Result<Option<Metadata>> {
    // Check each component so a symlinked skills or settings directory is never traversed.
    let mut target = home.to_path_buf();
    let mut segments = relative.components().peekable();
    while let Some(segment) = segments.next() {
        target.push(segment);
        let meta = match fs::symlink_metadata(&target) {
            Ok(meta) => meta,
            Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(err) => return Err(err),
        };
        if meta.is_symlink() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "symlinked agy profile path",
            ));
        }
        if segments.peek().is_none() {
            return Ok(Some(meta));
        }
        if !meta.is_dir() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "non-directory agy profile component",
            ));
        }
    }
    Ok(None)
}

fn files(home: &Path, relative: &Path, result: &mut BTreeSet<PathBuf>) -> io::Result<()> {
    if relative
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name.eq_ignore_ascii_case("antigravity-oauth-token"))
    {
        return Ok(());
    }
    match metadata(home, relative) {
        Ok(Some(meta)) if meta.is_file() => {
            result.insert(relative.to_path_buf());
        }
        Ok(Some(meta)) if meta.is_dir() => {
            for entry in fs::read_dir(home.join(relative))? {
                files(home, &relative.join(entry?.file_name()), result)?;
            }
        }
        Ok(_) => {}
        Err(err) if err.kind() == io::ErrorKind::InvalidInput => {}
        Err(err) => return Err(err),
    }
    Ok(())
}

fn selected_files(home: &Path) -> io::Result<BTreeSet<PathBuf>> {
    let mut result = BTreeSet::new();
    for rel in MIRRORED_PATHS {
        files(home, Path::new(rel), &mut result)?;
    }
    Ok(result)
}

fn open_file(path: &Path) -> io::Result<File> {
    let mut opts = OpenOptions::new();
    open_options_nofollow(opts.read(true));
    let file = opts.open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "non-regular agy profile file",
        ));
    }
    Ok(file)
}

fn read_file(path: &Path) -> io::Result<Vec<u8>> {
    let mut result = Vec::new();
    open_file(path)?.read_to_end(&mut result)?;
    Ok(result)
}

#[cfg(target_os = "macos")]
fn is_conversation(path: &Path) -> bool {
    path.starts_with(".gemini/antigravity-cli/conversations")
        || path.starts_with(".gemini/antigravity/conversations")
}

#[cfg(target_os = "macos")]
#[derive(Clone, Copy, PartialEq, Eq)]
struct Revision {
    device: u64,
    inode: u64,
    changed: (i64, i64),
    modified: (i64, i64),
    length: u64,
}

#[cfg(target_os = "macos")]
impl From<&Metadata> for Revision {
    fn from(meta: &Metadata) -> Self {
        Self {
            device: meta.dev(),
            inode: meta.ino(),
            changed: (meta.ctime(), meta.ctime_nsec()),
            modified: (meta.mtime(), meta.mtime_nsec()),
            length: meta.len(),
        }
    }
}

#[cfg(target_os = "macos")]
fn try_clone_private(source: &Path, target: &Path, mode: u32) -> io::Result<Option<Revision>> {
    use std::os::unix::fs::PermissionsExt;

    let file = open_file(source)?;
    let revision = Revision::from(&file.metadata()?);
    let parent = target.parent().ok_or(io::ErrorKind::InvalidInput)?;
    create_private_dir_atomic(parent, true)?;
    // clonefile copies source attributes. Keep the clone in a private directory
    // until its mode is set and it can replace the destination atomically.
    let temporary = parent.join(format!(".pdd-agy-{}.tmp", uuid::Uuid::new_v4()));
    let clone = temporary.join("file");
    let name = CString::new(clone.as_os_str().as_bytes())?;
    create_private_dir_atomic(&temporary, false)?;
    let result = (|| {
        // The descriptor refers to a regular file opened without following a symlink.
        if unsafe { libc::fclonefileat(file.as_raw_fd(), libc::AT_FDCWD, name.as_ptr(), 0) } != 0 {
            let error = io::Error::last_os_error();
            return match error.raw_os_error() {
                Some(libc::ENOTSUP | libc::EXDEV) => Ok(None),
                _ => Err(error),
            };
        }
        fs::set_permissions(&clone, fs::Permissions::from_mode(mode))?;
        fs::rename(&clone, target)?;
        Ok(Some(revision))
    })();
    let _ = fs::remove_dir_all(&temporary);
    result
}

fn preserve_completed_onboarding(previous: &[u8], changed: Option<Vec<u8>>) -> Option<Vec<u8>> {
    let Ok(before) = serde_json::from_slice::<Map<String, Value>>(previous) else {
        return changed;
    };
    let complete: Vec<_> = [
        "onboardingComplete",
        "consumerOnboardingComplete",
        "enterpriseOnboardingComplete",
    ]
    .into_iter()
    .filter(|key| before.get(*key).and_then(Value::as_bool) == Some(true))
    .collect();
    if complete.is_empty() {
        return changed;
    }
    let Some(bytes) = changed else {
        return Some(previous.to_vec());
    };
    let Ok(mut after) = serde_json::from_slice::<Map<String, Value>>(&bytes) else {
        return Some(previous.to_vec());
    };
    for key in complete {
        after.insert(key.into(), Value::Bool(true));
    }
    if after == before {
        return Some(previous.to_vec());
    }
    Some(serde_json::to_vec(&after).unwrap_or(bytes))
}

pub(super) struct Profile {
    personal: PathBuf,
    isolated: PathBuf,
    initial: BTreeMap<PathBuf, Initial>,
}

enum Initial {
    Copied([u8; 32]),
    #[cfg(target_os = "macos")]
    Cloned {
        personal: Revision,
        isolated: Revision,
    },
}

impl Profile {
    pub(super) fn stage(personal: &Path, isolated: &Path) -> io::Result<Self> {
        create_private_dir_atomic(isolated, false)?;
        let mut initial = BTreeMap::new();
        for relative in selected_files(personal)? {
            let source = personal.join(&relative);
            let target = isolated.join(&relative);
            #[cfg(target_os = "macos")]
            if is_conversation(&relative) {
                if let Some(personal) = try_clone_private(&source, &target, 0o600)? {
                    let isolated = Revision::from(&fs::metadata(&target)?);
                    initial.insert(relative, Initial::Cloned { personal, isolated });
                    continue;
                }
            }
            let bytes = read_file(&source)?;
            write_atomic_private(&target, &bytes, 0o700, 0o600).map_err(io::Error::other)?;
            initial.insert(relative, Initial::Copied(Sha256::digest(bytes).into()));
        }
        Ok(Self {
            personal: personal.to_path_buf(),
            isolated: isolated.to_path_buf(),
            initial,
        })
    }

    pub(super) fn write_back(&self) -> io::Result<()> {
        let after = selected_files(&self.isolated)?;
        let all: BTreeSet<_> = self.initial.keys().chain(after.iter()).collect();
        for relative in all {
            let before = match self.initial.get(relative) {
                Some(Initial::Copied(hash)) => Some(*hash),
                #[cfg(target_os = "macos")]
                Some(Initial::Cloned { personal, isolated }) => {
                    self.write_back_conversation(relative, Some(*personal), Some(*isolated))?;
                    continue;
                }
                #[cfg(target_os = "macos")]
                None if is_conversation(relative) => {
                    self.write_back_conversation(relative, None, None)?;
                    continue;
                }
                None => None,
            };
            let mut changed = if after.contains(relative) {
                Some(read_file(&self.isolated.join(relative))?)
            } else {
                // A replacement with a symlink or non-regular file is not a deletion.
                if !matches!(metadata(&self.isolated, relative), Ok(None)) {
                    continue;
                }
                None
            };
            let new_hash = changed
                .as_ref()
                .map(|bytes| <[u8; 32]>::from(Sha256::digest(bytes)));
            if new_hash == before {
                continue;
            }

            let personal_path = self.personal.join(relative);
            let personal_metadata = match metadata(&self.personal, relative) {
                Ok(meta) => meta,
                Err(err) if err.kind() == io::ErrorKind::InvalidInput => continue,
                Err(err) => return Err(err),
            };
            let current_bytes = match personal_metadata {
                Some(ref meta) if meta.is_file() => Some(read_file(&personal_path)?),
                None => None,
                _ => continue,
            };
            let current_hash = current_bytes
                .as_ref()
                .map(|bytes| <[u8; 32]>::from(Sha256::digest(bytes)));
            if current_hash != before {
                continue;
            }
            if relative.as_path() == Path::new(ONBOARDING_PATH) {
                if let Some(bytes) = &current_bytes {
                    changed = preserve_completed_onboarding(bytes, changed);
                }
            }
            if changed == current_bytes {
                continue;
            }
            if let Some(bytes) = changed {
                #[cfg(unix)]
                let mode = {
                    use std::os::unix::fs::PermissionsExt;
                    personal_metadata
                        .as_ref()
                        .map_or(0o600, |m| m.permissions().mode() & 0o777)
                };
                #[cfg(not(unix))]
                let mode = 0o600;
                write_atomic_private(&personal_path, &bytes, 0o700, mode)
                    .map_err(io::Error::other)?;
            } else {
                fs::remove_file(personal_path)?;
            }
        }
        Ok(())
    }

    #[cfg(target_os = "macos")]
    fn write_back_conversation(
        &self,
        relative: &Path,
        personal_before: Option<Revision>,
        isolated_before: Option<Revision>,
    ) -> io::Result<()> {
        let isolated = metadata(&self.isolated, relative);
        let personal = metadata(&self.personal, relative);
        let (isolated, personal) = match (isolated, personal) {
            (Ok(isolated), Ok(personal))
                if isolated.as_ref().is_none_or(Metadata::is_file)
                    && personal.as_ref().is_none_or(Metadata::is_file) =>
            {
                (isolated, personal)
            }
            (Err(error), _) | (_, Err(error)) if error.kind() != io::ErrorKind::InvalidInput => {
                return Err(error);
            }
            _ => return Ok(()),
        };
        if isolated.as_ref().map(Revision::from) == isolated_before
            || personal.as_ref().map(Revision::from) != personal_before
        {
            return Ok(());
        }
        let target = self.personal.join(relative);
        if isolated.is_some() {
            let source = self.isolated.join(relative);
            let mode = personal.as_ref().map_or(0o600, |m| m.mode() & 0o777);
            if try_clone_private(&source, &target, mode)?.is_none() {
                let bytes = read_file(&source)?;
                write_atomic_private(&target, &bytes, 0o700, mode).map_err(io::Error::other)?;
            }
            Ok(())
        } else {
            fs::remove_file(target)
        }
    }
}
