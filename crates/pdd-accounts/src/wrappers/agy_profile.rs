// Prompt: prompts/cli/pdd-agy.prompt.md

use super::session::strip_pdd_env;
use pdd_infra::fs_safe::{create_private_dir_atomic, open_options_nofollow, write_atomic_private};
use serde_json::{Map, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs::{self, Metadata, OpenOptions};
use std::io::{self, Read};
use std::path::{Path, PathBuf};

pub(crate) const TOKEN_PATH: &str = ".gemini/antigravity-cli/antigravity-oauth-token";
const ONBOARDING_PATH: &str = ".gemini/antigravity-cli/cache/onboarding.json";

const COPIED_FILES: &[&str] = &[
    ".gemini/antigravity-cli/settings.json",
    ONBOARDING_PATH,
    ".gemini/antigravity-cli/mcp_config.json",
    ".gemini/antigravity/mcp_config.json",
    ".gemini/config/mcp_config.json",
];

const SHARED_DIRS: &[&str] = &[
    ".gemini/antigravity-cli/conversations",
    ".gemini/antigravity-cli/conversations_precompact",
    ".gemini/antigravity-cli/brain",
    ".gemini/antigravity-cli/skills",
    ".gemini/antigravity/conversations",
    ".gemini/antigravity/conversations_precompact",
    ".gemini/antigravity/brain",
    ".gemini/antigravity/skills",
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

fn regular_file(home: &Path, relative: &Path) -> io::Result<Option<Metadata>> {
    match metadata(home, relative) {
        Ok(Some(meta)) if meta.is_file() => Ok(Some(meta)),
        Ok(None) => Ok(None),
        Ok(Some(_)) => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "non-regular agy profile file",
        )),
        Err(error) => Err(error),
    }
}

fn link_entry(source: &Path, destination: &Path) -> io::Result<()> {
    create_private_dir_atomic(destination.parent().expect("session entry parent"), true)?;
    #[cfg(unix)]
    return std::os::unix::fs::symlink(source, destination);
    #[cfg(windows)]
    if source.is_dir() {
        std::os::windows::fs::symlink_dir(source, destination)
    } else {
        std::os::windows::fs::symlink_file(source, destination)
    }
}

fn migrate_cli_conversations(personal: &Path) -> io::Result<()> {
    let current = Path::new(".gemini/antigravity-cli/conversations");
    let legacy = Path::new(".gemini/antigravity-cli/cascade");
    if !matches!(metadata(personal, current), Ok(None))
        || !matches!(metadata(personal, legacy), Ok(Some(meta)) if meta.is_dir())
    {
        return Ok(());
    }
    match fs::rename(personal.join(legacy), personal.join(current)) {
        // Plain agy or another wrapper may have completed the same migration.
        Err(error)
            if matches!(metadata(personal, current), Ok(Some(meta)) if meta.is_dir())
                && matches!(
                    error.kind(),
                    io::ErrorKind::NotFound
                        | io::ErrorKind::AlreadyExists
                        | io::ErrorKind::DirectoryNotEmpty
                ) =>
        {
            Ok(())
        }
        result => result,
    }
}

fn link_profile_dirs(personal: &Path, isolated: &Path) -> io::Result<()> {
    migrate_cli_conversations(personal)?;
    for path in SHARED_DIRS {
        let relative = Path::new(path);
        let source = personal.join(relative);
        match metadata(personal, relative) {
            Ok(Some(meta)) if meta.is_dir() => {}
            Ok(None) => create_private_dir_atomic(&source, true)?,
            Ok(Some(_)) => continue,
            Err(error) if error.kind() == io::ErrorKind::InvalidInput => continue,
            Err(error) => return Err(error),
        }
        link_entry(&source, &isolated.join(relative))?;
    }
    Ok(())
}

fn config_home(personal: &Path, env: &BTreeMap<String, String>) -> PathBuf {
    env.get("XDG_CONFIG_HOME")
        .map(PathBuf::from)
        .filter(|path| path.is_absolute())
        .unwrap_or_else(|| personal.join(".config"))
}

fn link_tool_config(
    personal: &Path,
    isolated: &Path,
    env: &BTreeMap<String, String>,
) -> io::Result<()> {
    let config = config_home(personal, env);
    for (source, target) in [
        (personal.join(".gitconfig"), ".gitconfig"),
        (personal.join(".ssh"), ".ssh"),
        (personal.join(".npmrc"), ".npmrc"),
        (personal.join(".npm"), ".npm"),
        (personal.join(".cargo"), ".cargo"),
        (personal.join(".rustup"), ".rustup"),
        (config.join("git"), ".config/git"),
        (config.join("gh"), ".config/gh"),
    ] {
        match fs::metadata(&source) {
            Ok(_) => link_entry(&source, &isolated.join(target))?,
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

fn read_file(path: &Path) -> io::Result<Vec<u8>> {
    let mut opts = OpenOptions::new();
    open_options_nofollow(opts.read(true));
    let mut file = opts.open(path)?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "non-regular agy profile file",
        ));
    }
    let mut result = Vec::new();
    file.read_to_end(&mut result)?;
    Ok(result)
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
    initial: BTreeMap<&'static str, [u8; 32]>,
}

impl Profile {
    pub(super) fn stage(
        personal: &Path,
        isolated: &Path,
        env: &BTreeMap<String, String>,
    ) -> io::Result<Self> {
        create_private_dir_atomic(isolated, false)?;
        create_private_dir_atomic(personal, true)?;
        let personal = fs::canonicalize(personal)?;
        link_profile_dirs(&personal, isolated)?;
        link_tool_config(&personal, isolated, env)?;

        let mut initial = BTreeMap::new();
        for &path in COPIED_FILES {
            let relative = Path::new(path);
            match regular_file(&personal, relative) {
                Ok(Some(_)) => {}
                Ok(None) => continue,
                Err(error) if error.kind() == io::ErrorKind::InvalidInput => continue,
                Err(error) => return Err(error),
            }
            let bytes = read_file(&personal.join(relative))?;
            write_atomic_private(&isolated.join(relative), &bytes, 0o700, 0o600)
                .map_err(io::Error::other)?;
            initial.insert(path, Sha256::digest(bytes).into());
        }
        Ok(Self {
            personal,
            isolated: isolated.to_path_buf(),
            initial,
        })
    }

    pub(super) fn child_env(&self, env: &BTreeMap<String, String>) -> BTreeMap<String, String> {
        let mut child = isolated_agy_env(env, &self.isolated);
        let git_home = self.personal.join(".gitconfig");
        let git_xdg = config_home(&self.personal, env).join("git/config");
        // Git normally reads both files in order. Keep that behavior when both exist.
        let single_config = match (git_home.is_file(), git_xdg.is_file()) {
            (true, false) => Some(git_home),
            (false, true) => Some(git_xdg),
            _ => None,
        };
        if let Some(path) = single_config {
            child
                .entry("GIT_CONFIG_GLOBAL".into())
                .or_insert_with(|| path.to_string_lossy().into_owned());
        }
        child
    }

    pub(super) fn write_back(&self) -> io::Result<()> {
        for &path in COPIED_FILES {
            let relative = Path::new(path);
            let before = self.initial.get(path).copied();
            let mut changed = match regular_file(&self.isolated, relative) {
                Ok(Some(_)) => Some(read_file(&self.isolated.join(relative))?),
                Ok(None) => None,
                Err(error) if error.kind() == io::ErrorKind::InvalidInput => continue,
                Err(error) => return Err(error),
            };
            let new_hash = changed
                .as_ref()
                .map(|bytes| <[u8; 32]>::from(Sha256::digest(bytes)));
            if new_hash == before {
                continue;
            }

            let personal_path = self.personal.join(relative);
            let personal_metadata = match regular_file(&self.personal, relative) {
                Ok(meta) => meta,
                Err(err) if err.kind() == io::ErrorKind::InvalidInput => continue,
                Err(err) => return Err(err),
            };
            let current_bytes = match personal_metadata {
                Some(_) => Some(read_file(&personal_path)?),
                None => None,
            };
            let current_hash = current_bytes
                .as_ref()
                .map(|bytes| <[u8; 32]>::from(Sha256::digest(bytes)));
            if current_hash != before {
                continue;
            }
            if path == ONBOARDING_PATH {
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
}
