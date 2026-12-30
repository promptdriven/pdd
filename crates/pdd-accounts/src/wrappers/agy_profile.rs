// Prompt: prompts/cli/pdd-agy.prompt.md

use super::session::strip_pdd_env;
use pdd_infra::fs_safe::{create_private_dir_atomic, open_options_nofollow, write_atomic_private};
use pdd_infra::redact::redact_secrets;
use pdd_infra::subprocess::lookup_env_ci;
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs::{self, FileType, Metadata, OpenOptions};
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use uuid::Uuid;

pub(crate) const TOKEN_PATH: &str = ".gemini/antigravity-cli/antigravity-oauth-token";
const ONBOARDING_PATH: &str = ".gemini/antigravity-cli/cache/onboarding.json";

const RESUME_PATH: &str = ".gemini/antigravity-cli/cache/last_conversations.json";
const SUMMARY_DB: &str = ".gemini/antigravity-cli/conversation_summaries.db";
const XDG_HOME_DIRS: [(&str, &str); 4] = [
    ("XDG_CONFIG_HOME", ".config"),
    ("XDG_CACHE_HOME", ".cache"),
    ("XDG_DATA_HOME", ".local/share"),
    ("XDG_STATE_HOME", ".local/state"),
];
const PROFILE_BRANCHES: &[&str] = &[
    "",
    ".gemini",
    ".gemini/antigravity-cli",
    ".gemini/antigravity-cli/cache",
    ".gemini/antigravity",
    ".gemini/config",
];

const DATA_DIRS: &[&str] = &[
    ".gemini/antigravity-cli/conversations",
    ".gemini/antigravity-cli/conversations_precompact",
    ".gemini/antigravity-cli/brain",
    ".gemini/antigravity-cli/skills",
    ".gemini/antigravity-cli/presence",
    ".gemini/antigravity-cli/knowledge",
    ".gemini/antigravity-cli/crashes",
    ".gemini/antigravity-cli/log",
    ".gemini/antigravity-cli/mcp",
    ".gemini/antigravity-cli/annotations",
    ".gemini/antigravity-cli/implicit",
    ".gemini/antigravity-cli/scratch",
    ".gemini/antigravity-cli/media_cas",
    ".gemini/antigravity-cli/bin",
    ".gemini/antigravity-cli/builtin",
    ".gemini/antigravity-browser-profile",
    ".gemini/antigravity/cache",
    ".gemini/antigravity/conversations",
    ".gemini/antigravity/conversations_precompact",
    ".gemini/antigravity/brain",
    ".gemini/antigravity/skills",
    ".gemini/config/cache",
    ".gemini/config/skills",
    ".gemini/config/plugins",
    ".gemini/config/projects",
    ".gemini/config/sidecars",
    ".gemini/skills",
];

pub(super) type ResumeIndex = BTreeMap<String, String>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ResumeFileFingerprint {
    pub dev: u64,
    pub ino: u64,
    pub mtime_sec: i64,
    pub mtime_nsec: i64,
    pub ctime_sec: i64,
    pub ctime_nsec: i64,
    pub len: u64,
}

impl ResumeFileFingerprint {
    pub(super) fn from_metadata(meta: &Metadata) -> Self {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Self {
                dev: meta.dev(),
                ino: meta.ino(),
                mtime_sec: meta.mtime(),
                mtime_nsec: meta.mtime_nsec(),
                ctime_sec: meta.ctime(),
                ctime_nsec: meta.ctime_nsec(),
                len: meta.len(),
            }
        }
        #[cfg(not(unix))]
        {
            let to_parts = |time: io::Result<std::time::SystemTime>| -> (i64, i64) {
                time.ok()
                    .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
                    .map_or((0, 0), |d| (d.as_secs() as i64, d.subsec_nanos() as i64))
            };
            let (mtime_sec, mtime_nsec) = to_parts(meta.modified());
            let (ctime_sec, ctime_nsec) = to_parts(meta.created());
            Self {
                dev: 0,
                ino: 0,
                mtime_sec,
                mtime_nsec,
                ctime_sec,
                ctime_nsec,
                len: meta.len(),
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ResumeReadDecision {
    pub should_read: bool,
    pub reason: &'static str,
}

pub(super) fn should_read_resume_index(
    previous_fingerprint: Option<ResumeFileFingerprint>,
    current_fingerprint: Option<ResumeFileFingerprint>,
    force_final_check: bool,
) -> ResumeReadDecision {
    let Some(current) = current_fingerprint else {
        return ResumeReadDecision {
            should_read: false,
            reason: "file_absent",
        };
    };
    if force_final_check {
        return ResumeReadDecision {
            should_read: true,
            reason: "forced_final",
        };
    }
    if previous_fingerprint == Some(current) {
        return ResumeReadDecision {
            should_read: false,
            reason: "unchanged",
        };
    }
    ResumeReadDecision {
        should_read: true,
        reason: "changed",
    }
}

pub(crate) fn isolated_agy_env(
    env: &BTreeMap<String, String>,
    home: &Path,
    isolate_xdg: bool,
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
                    | "JETSKI_OAUTH_TOKEN"
                    | "AICODE_ENDPOINT_URL"
                    | "ANTIGRAVITY_APP_DATA_DIR"
                    | "ANTIGRAVITY_EXECUTABLE_DATA_DIR"
                    | "ANTIGRAVITY_SIDECAR_APP_DATA_DIR"
                    | "ANTIGRAVITY_CREDENTIAL_SCOPE"
                    | "GEMINI_HOME"
                    | "JETSKI_APP_DATA_DIR"
            )
    });
    child.insert("HOME".into(), home.to_string_lossy().into_owned());
    child.insert("USERPROFILE".into(), home.to_string_lossy().into_owned());
    if isolate_xdg {
        for (key, folder) in XDG_HOME_DIRS {
            child.insert(key.into(), home.join(folder).to_string_lossy().into_owned());
        }
    }
    child.insert("AGY_CLI_FORCE_FILE_TOKEN_STORAGE".into(), "true".into());
    child.insert("AGY_CLI_DISABLE_AUTO_UPDATE".into(), "true".into());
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

fn ensure_data_dirs(personal: &Path) -> io::Result<()> {
    migrate_cli_conversations(personal)?;
    for relative in PROFILE_BRANCHES.iter().chain(DATA_DIRS).map(Path::new) {
        if relative.as_os_str().is_empty() {
            continue;
        }
        match metadata(personal, relative) {
            Ok(None) => create_private_dir_atomic(&personal.join(relative), true)?,
            Ok(Some(_)) => {}
            Err(error) if error.kind() == io::ErrorKind::InvalidInput => {}
            Err(error) => return Err(error),
        }
    }
    Ok(())
}

fn private_agy_path(relative: &Path) -> bool {
    if !relative.starts_with(".gemini") {
        return false;
    }
    if relative == Path::new(".gemini/antigravity-cli/cascade")
        || relative == Path::new(ONBOARDING_PATH)
        || relative == Path::new(RESUME_PATH)
        || relative == Path::new(SUMMARY_DB)
    {
        return true;
    }
    relative.iter().any(|component| {
        let name = component.to_string_lossy().to_ascii_lowercase();
        matches!(
            name.as_str(),
            "antigravity-oauth-token"
                | "oauth_creds.json"
                | "daemon"
                | "updater"
                | "persistent_terminals"
        ) || [
            ".pid",
            ".sock",
            ".lock",
            ".db-wal",
            ".db-shm",
            ".db-journal",
            ".tmp",
        ]
        .iter()
        .any(|suffix| name.ends_with(suffix))
    })
}

fn linkable(personal: &Path, relative: &Path, kind: FileType) -> bool {
    if relative
        .file_name()
        .is_some_and(|name| name.eq_ignore_ascii_case(".gemini"))
        || PROFILE_BRANCHES
            .iter()
            .any(|branch| relative == Path::new(branch))
        || private_agy_path(relative)
    {
        return false;
    }
    if relative.starts_with(".gemini") && !(kind.is_file() || kind.is_dir() || kind.is_symlink()) {
        return false;
    }
    if kind.is_symlink() {
        if let Ok(target) = fs::canonicalize(personal.join(relative)) {
            let gemini = personal.join(".gemini");
            if gemini.starts_with(&target) {
                return false;
            }
            if let Ok(target_relative) = target.strip_prefix(personal) {
                if target.starts_with(&gemini)
                    && (!relative.starts_with(".gemini")
                        || private_agy_path(target_relative)
                        || PROFILE_BRANCHES
                            .iter()
                            .any(|branch| target_relative == Path::new(branch)))
                {
                    return false;
                }
            }
        }
    }
    true
}

fn same_file(before: &Metadata, current: &Metadata) -> bool {
    if before.len() != current.len() || before.modified().ok() != current.modified().ok() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        before.dev() == current.dev()
            && before.ino() == current.ino()
            && before.ctime() == current.ctime()
            && before.ctime_nsec() == current.ctime_nsec()
    }
    #[cfg(not(unix))]
    {
        before.created().ok() == current.created().ok()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum MergeResumeOutcome {
    /// Changes were persisted (or personal index already matched / needed no write).
    Applied,
    /// Personal index path is permanently unsafe/non-regular (e.g., symlinked dir); stop retrying.
    PermanentSkip,
    /// Transient CAS contention, transient file-swap race, or temporarily unreadable/malformed JSON.
    Retryable,
}

enum ReadResumeOutcome {
    Ready(ResumeIndex, Option<Metadata>),
    PermanentSkip,
    Retryable,
}

fn read_resume_index_with_meta(home: &Path) -> io::Result<ReadResumeOutcome> {
    let relative = Path::new(RESUME_PATH);
    match regular_file(home, relative) {
        Ok(Some(meta)) => match read_file(&home.join(relative)) {
            Ok(bytes) => match serde_json::from_slice(&bytes) {
                Ok(idx) => Ok(ReadResumeOutcome::Ready(idx, Some(meta))),
                Err(_) => Ok(ReadResumeOutcome::Retryable),
            },
            // Any transient read error (file-swap NotFound, Windows sharing PermissionDenied,
            // Interrupted, etc.) must retry with backoff rather than terminating the watcher.
            Err(_) => Ok(ReadResumeOutcome::Retryable),
        },
        Ok(None) => Ok(ReadResumeOutcome::Ready(ResumeIndex::new(), None)),
        Err(error) if error.kind() == io::ErrorKind::InvalidInput => {
            Ok(ReadResumeOutcome::PermanentSkip)
        }
        Err(_) => Ok(ReadResumeOutcome::Retryable),
    }
}

fn read_resume_index(home: &Path) -> io::Result<Option<ResumeIndex>> {
    match read_resume_index_with_meta(home)? {
        ReadResumeOutcome::Ready(idx, _) => Ok(Some(idx)),
        ReadResumeOutcome::PermanentSkip | ReadResumeOutcome::Retryable => Ok(None),
    }
}

fn is_secret_persisted_agy_file(relative: &Path) -> bool {
    relative.starts_with(".gemini")
        && relative.file_name().is_some_and(|name| {
            let lower = name.to_string_lossy().to_ascii_lowercase();
            matches!(
                lower.as_str(),
                "plugin-secrets.json" | "acp-auth-state.json"
            )
        })
}

fn is_transient_entry(relative: &Path) -> bool {
    relative.iter().any(|component| {
        let name = component.to_string_lossy().to_ascii_lowercase();
        name == ".ds_store"
            || name.starts_with(".pdd-agy-")
            || [
                ".pid",
                ".sock",
                ".lock",
                ".db-wal",
                ".db-shm",
                ".db-journal",
                ".tmp",
            ]
            .iter()
            .any(|suffix| name.ends_with(suffix))
    })
}

fn tighten_secret_file_permissions(path: &Path) -> io::Result<()> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(path, fs::Permissions::from_mode(0o600))?;
    }
    #[cfg(not(unix))]
    {
        let _ = path;
    }
    Ok(())
}

fn can_publish_directory(source_home: &Path, relative: &Path) -> io::Result<bool> {
    for entry in fs::read_dir(source_home.join(relative))? {
        let entry = entry?;
        let path = relative.join(entry.file_name());
        let kind = entry.file_type()?;
        if private_agy_path(&path)
            || is_transient_entry(&path)
            || !(kind.is_file() || kind.is_dir())
            || (kind.is_dir() && !can_publish_directory(source_home, &path)?)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn copy_dir_recursive(source: &Path, destination: &Path) -> io::Result<()> {
    create_private_dir_atomic(destination, true)?;
    for entry in fs::read_dir(source)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        let dst = destination.join(entry.file_name());
        if kind.is_dir() {
            copy_dir_recursive(&entry.path(), &dst)?;
        } else if kind.is_file() {
            let mut in_opts = OpenOptions::new();
            open_options_nofollow(in_opts.read(true));
            let mut input = in_opts.open(entry.path())?;
            let mut out_opts = OpenOptions::new();
            open_options_nofollow(out_opts.write(true).create_new(true));
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                out_opts.mode(0o600);
            }
            let mut output = out_opts.open(&dst)?;
            io::copy(&mut input, &mut output)?;
            output.set_permissions(input.metadata()?.permissions())?;
        } else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "cannot copy non-regular entry across devices",
            ));
        }
    }
    Ok(())
}

fn log_conflict(relative: &Path) {
    eprintln!(
        "pdd-agy: kept personal file changed during session: {}",
        redact_secrets(&relative.to_string_lossy(), &[])
    );
}

fn install_replacement(
    source: &Path,
    target: &Path,
    before: Option<&Metadata>,
) -> io::Result<bool> {
    if let Some(before) = before {
        if !matches!(fs::symlink_metadata(target), Ok(current) if current.is_file() && same_file(before, &current))
        {
            return Ok(false);
        }
        return fs::rename(source, target).map(|_| true);
    }

    // A new regular file can be installed without replacing a concurrent creator.
    let result = if source.is_file() {
        fs::hard_link(source, target)
    } else if target.symlink_metadata().is_ok() {
        return Ok(false);
    } else {
        fs::rename(source, target)
    };
    match result {
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => Ok(false),
        result => result.map(|_| true),
    }
}

fn publish(source: &Path, target: &Path, before: Option<&Metadata>) -> io::Result<bool> {
    match install_replacement(source, target, before) {
        Err(error) if error.kind() == io::ErrorKind::CrossesDevices && source.is_file() => {
            let temporary = target.with_file_name(format!(".pdd-agy-{}.tmp", Uuid::new_v4()));
            let result = (|| {
                let mut options = OpenOptions::new();
                open_options_nofollow(options.write(true).create_new(true));
                #[cfg(unix)]
                {
                    use std::os::unix::fs::OpenOptionsExt;
                    options.mode(0o600);
                }
                let mut output = options.open(&temporary)?;
                let mut options = OpenOptions::new();
                open_options_nofollow(options.read(true));
                let mut input = options.open(source)?;
                io::copy(&mut input, &mut output)?;
                output.set_permissions(input.metadata()?.permissions())?;
                drop(output);
                install_replacement(&temporary, target, before)
            })();
            let _ = fs::remove_file(temporary);
            result
        }
        Err(error)
            if error.kind() == io::ErrorKind::CrossesDevices
                && before.is_none()
                && source.is_dir() =>
        {
            let temporary = target.with_file_name(format!(".pdd-agy-dir-{}.tmp", Uuid::new_v4()));
            let result = (|| {
                copy_dir_recursive(source, &temporary)?;
                install_replacement(&temporary, target, None)
            })();
            let _ = fs::remove_dir_all(&temporary);
            result
        }
        result => result,
    }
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
    initial: BTreeMap<PathBuf, Metadata>,
    onboarding: Option<Vec<u8>>,
}

impl Profile {
    pub(super) fn stage(personal: &Path, isolated: &Path) -> io::Result<Self> {
        create_private_dir_atomic(isolated, false)?;
        create_private_dir_atomic(personal, true)?;
        let personal = fs::canonicalize(personal)?;
        ensure_data_dirs(&personal)?;
        let mut initial = BTreeMap::new();
        for branch in PROFILE_BRANCHES.iter().map(Path::new) {
            create_private_dir_atomic(&isolated.join(branch), true)?;
            if !branch.as_os_str().is_empty()
                && !matches!(metadata(&personal, branch), Ok(Some(meta)) if meta.is_dir())
            {
                continue;
            }
            for entry in fs::read_dir(personal.join(branch))? {
                let entry = entry?;
                let relative = branch.join(entry.file_name());
                let kind = entry.file_type()?;
                if linkable(&personal, &relative, kind) {
                    if kind.is_file() {
                        initial.insert(relative.clone(), entry.metadata()?);
                    }
                    link_entry(&entry.path(), &isolated.join(relative))?;
                }
            }
        }
        match regular_file(&personal, Path::new(SUMMARY_DB)) {
            Ok(Some(meta)) if matches!(metadata(&personal, Path::new(".gemini/antigravity-cli")), Ok(Some(dir)) if dir.is_dir()) =>
            {
                #[cfg(unix)]
                {
                    let _ = meta;
                    link_entry(&personal.join(SUMMARY_DB), &isolated.join(SUMMARY_DB))?;
                }
                #[cfg(not(unix))]
                {
                    let bytes = read_file(&personal.join(SUMMARY_DB))?;
                    write_atomic_private(&isolated.join(SUMMARY_DB), &bytes, 0o700, 0o600)
                        .map_err(io::Error::other)?;
                    initial.insert(PathBuf::from(SUMMARY_DB), meta);
                }
            }
            Ok(_) => {}
            Err(error) if error.kind() == io::ErrorKind::InvalidInput => {}
            Err(error) => return Err(error),
        }
        let mut onboarding = None;
        for path in [ONBOARDING_PATH, RESUME_PATH] {
            let relative = Path::new(path);
            match regular_file(&personal, relative) {
                Ok(Some(meta)) => {
                    let bytes = read_file(&personal.join(relative))?;
                    write_atomic_private(&isolated.join(relative), &bytes, 0o700, 0o600)
                        .map_err(io::Error::other)?;
                    if path == ONBOARDING_PATH {
                        onboarding = Some(bytes);
                        initial.insert(relative.to_path_buf(), meta);
                    }
                }
                Ok(None) => {}
                Err(error) if error.kind() == io::ErrorKind::InvalidInput => {}
                Err(error) => return Err(error),
            }
        }
        Ok(Self {
            personal,
            isolated: isolated.to_path_buf(),
            initial,
            onboarding,
        })
    }

    pub(super) fn resume_index(&self) -> io::Result<Option<ResumeIndex>> {
        read_resume_index(&self.isolated)
    }

    pub(super) fn resume_index_fingerprint(&self) -> io::Result<Option<ResumeFileFingerprint>> {
        let relative = Path::new(RESUME_PATH);
        match regular_file(&self.isolated, relative) {
            Ok(Some(meta)) => Ok(Some(ResumeFileFingerprint::from_metadata(&meta))),
            Ok(None) => Ok(None),
            Err(error) if error.kind() == io::ErrorKind::InvalidInput => Ok(None),
            Err(error) => Err(error),
        }
    }

    /// Checks `stat()` metadata before opening or JSON-parsing `last_conversations.json`,
    /// eliminating idle wrapper CPU burn when the file is absent or unchanged.
    pub(super) fn resume_index_if_changed(
        &self,
        last_fingerprint: &mut Option<ResumeFileFingerprint>,
        force_final_check: bool,
    ) -> io::Result<Option<ResumeIndex>> {
        let current_fp = self.resume_index_fingerprint()?;
        let decision = should_read_resume_index(*last_fingerprint, current_fp, force_final_check);
        if !decision.should_read {
            if current_fp.is_none() {
                *last_fingerprint = None;
            }
            return Ok(None);
        }
        *last_fingerprint = current_fp;
        read_resume_index(&self.isolated)
    }

    /// Merges changed entries from `latest` (relative to `previous`) into personal
    /// `last_conversations.json` with CAS retry on concurrent file replacement.
    /// When `preferred_conversation` is provided and appears under any changed workspace alias
    /// in `latest`, all reconciled workspace aliases converge to that latest reported ID.
    pub(super) fn merge_resume_index_with_aliases(
        &self,
        previous: &ResumeIndex,
        latest: &ResumeIndex,
        workspace_aliases: &[String],
        preferred_conversation: Option<&str>,
        expected_personal: &mut BTreeMap<String, Option<String>>,
    ) -> io::Result<MergeResumeOutcome> {
        self.merge_resume_index_with_aliases_hook(
            previous,
            latest,
            workspace_aliases,
            preferred_conversation,
            expected_personal,
            |_| {},
        )
    }

    fn merge_resume_index_with_aliases_hook(
        &self,
        previous: &ResumeIndex,
        latest: &ResumeIndex,
        workspace_aliases: &[String],
        preferred_conversation: Option<&str>,
        expected_personal: &mut BTreeMap<String, Option<String>>,
        mut on_before_install: impl FnMut(usize),
    ) -> io::Result<MergeResumeOutcome> {
        const MAX_CAS_ATTEMPTS: usize = 4;
        // Prefer the latest Herdr-reported ID whenever it is still present under any workspace
        // alias in `latest` (including a reversal back to the original snapshot ID after blocked
        // merges), so reconciliation never persists an obsolete intermediate ID.
        let changed_alias_conversation = preferred_conversation
            .filter(|pref| {
                workspace_aliases
                    .iter()
                    .any(|alias| latest.get(alias).map(String::as_str) == Some(*pref))
            })
            .map(str::to_string)
            .or_else(|| {
                workspace_aliases.iter().find_map(|alias| {
                    let new_id = latest.get(alias)?;
                    (previous.get(alias) != Some(new_id)).then(|| new_id.clone())
                })
            });
        let target = self.personal.join(RESUME_PATH);

        for attempt in 0..MAX_CAS_ATTEMPTS {
            let (mut personal, before_meta) = match read_resume_index_with_meta(&self.personal)? {
                ReadResumeOutcome::Ready(idx, meta) => (idx, meta),
                ReadResumeOutcome::PermanentSkip => return Ok(MergeResumeOutcome::PermanentSkip),
                ReadResumeOutcome::Retryable => continue,
            };
            let mut changed = false;
            let mut written_keys: Vec<(String, String)> = Vec::new();
            let mut deferred_expected: Vec<(String, String)> = Vec::new();
            let mut updated_aliases: std::collections::BTreeSet<String> =
                std::collections::BTreeSet::new();
            let mut externally_matched_aliases: std::collections::BTreeSet<String> =
                std::collections::BTreeSet::new();
            for (workspace, conversation) in latest {
                if previous.get(workspace) != Some(conversation) {
                    let expected = expected_personal
                        .get(workspace)
                        .map(|v| v.as_deref())
                        .unwrap_or_else(|| previous.get(workspace).map(String::as_str));
                    if personal.get(workspace).map(String::as_str) == expected {
                        personal.insert(workspace.clone(), conversation.clone());
                        written_keys.push((workspace.clone(), conversation.clone()));
                        if workspace_aliases.iter().any(|alias| alias == workspace) {
                            updated_aliases.insert(workspace.clone());
                        }
                        changed = true;
                    } else if personal.get(workspace).map(String::as_str)
                        == Some(conversation.as_str())
                    {
                        // Another window already persisted this exact conversation and this window
                        // resumed it; defer expectation updates until after this poll finishes so
                        // neither a later-sorted alias nor sibling reconciliation overwrites it.
                        deferred_expected.push((workspace.clone(), conversation.clone()));
                        if workspace_aliases.iter().any(|alias| alias == workspace) {
                            externally_matched_aliases.insert(workspace.clone());
                            for alias in workspace_aliases {
                                if personal.get(alias).map(String::as_str)
                                    == Some(conversation.as_str())
                                {
                                    deferred_expected.push((alias.clone(), conversation.clone()));
                                    externally_matched_aliases.insert(alias.clone());
                                }
                            }
                        }
                    }
                }
            }
            // Only treat `preferred_conversation` as a post-merge reversal when NO workspace
            // alias differed from `previous` (i.e., `latest` returned to `previous` after an
            // earlier merge updated `expected_personal`). When an alias DID attempt an update
            // relative to `previous` and lost its CAS check, we must NOT reconcile sibling
            // aliases and split the personal index.
            let any_alias_attempted_update = workspace_aliases
                .iter()
                .any(|alias| latest.get(alias) != previous.get(alias));
            let preferred_reconciles_reversal = !any_alias_attempted_update
                && changed_alias_conversation.as_deref().is_some_and(|pref| {
                    workspace_aliases.iter().any(|alias| {
                        let exp = expected_personal.get(alias).and_then(|v| v.as_deref());
                        exp.is_some()
                            && exp != Some(pref)
                            && personal.get(alias).map(String::as_str) == exp
                    })
                });
            // Reconcile equivalent workspace keys ONLY when this session actually updated at
            // least one originating alias or is reconciling a tracked post-merge reversal
            // (never manufacturing a split `{canonical: B, logical: X}` when another window
            // concurrently modified our originating alias to `X`).
            if !updated_aliases.is_empty() || preferred_reconciles_reversal {
                if let Some(ref new_conv) = changed_alias_conversation {
                    for alias in workspace_aliases {
                        if externally_matched_aliases.contains(alias) {
                            continue;
                        }
                        let expected = expected_personal
                            .get(alias)
                            .map(|v| v.as_deref())
                            .unwrap_or_else(|| previous.get(alias).map(String::as_str));
                        if personal.contains_key(alias)
                            && (personal.get(alias).map(String::as_str) == expected
                                || updated_aliases.contains(alias))
                            && personal.get(alias).map(String::as_str) != Some(new_conv.as_str())
                        {
                            personal.insert(alias.clone(), new_conv.clone());
                            written_keys.push((alias.clone(), new_conv.clone()));
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                for (k, v) in deferred_expected {
                    expected_personal.insert(k, Some(v));
                }
                return Ok(MergeResumeOutcome::Applied);
            }

            if let Some(parent) = target.parent() {
                match create_private_dir_atomic(parent, true) {
                    Ok(()) => {}
                    Err(err) if err.kind() == io::ErrorKind::InvalidInput => {
                        return Ok(MergeResumeOutcome::PermanentSkip);
                    }
                    Err(_) => continue,
                }
            }
            let content = serde_json::to_vec(&personal).map_err(io::Error::other)?;
            let tmp = target.with_file_name(format!(".pdd-agy-resume-{}.tmp", Uuid::new_v4()));
            on_before_install(attempt);
            let install_res = (|| -> io::Result<bool> {
                let mut opts = OpenOptions::new();
                open_options_nofollow(opts.write(true).create_new(true));
                #[cfg(unix)]
                {
                    use std::os::unix::fs::OpenOptionsExt;
                    opts.mode(0o600);
                }
                let mut file = opts.open(&tmp)?;
                io::Write::write_all(&mut file, &content)?;
                file.sync_all()?;
                drop(file);
                install_replacement(&tmp, &target, before_meta.as_ref())
            })();
            let _ = fs::remove_file(&tmp);
            match install_res {
                Ok(true) => {
                    for (k, v) in deferred_expected {
                        expected_personal.insert(k, Some(v));
                    }
                    for (k, v) in written_keys {
                        expected_personal.insert(k, Some(v));
                    }
                    return Ok(MergeResumeOutcome::Applied);
                }
                Ok(false) => continue,
                Err(err) if err.kind() == io::ErrorKind::InvalidInput => {
                    return Ok(MergeResumeOutcome::PermanentSkip);
                }
                Err(_) => continue,
            }
        }
        Ok(MergeResumeOutcome::Retryable)
    }

    pub(super) fn child_env(&self, env: &BTreeMap<String, String>) -> BTreeMap<String, String> {
        self.child_env_for_platform(env, cfg!(windows))
    }

    fn child_env_for_platform(
        &self,
        env: &BTreeMap<String, String>,
        is_windows: bool,
    ) -> BTreeMap<String, String> {
        let mut child = isolated_agy_env(env, &self.isolated, false);
        super::session::remove_env_key_for_platform(&mut child, "HERDR_PDD_WRAPPER", is_windows);
        super::session::remove_env_key_for_platform(
            &mut child,
            "HERDR_PDD_WRAPPER_PID",
            is_windows,
        );
        for (key, folder) in XDG_HOME_DIRS {
            let value = if is_windows {
                lookup_env_ci(&child, key)
            } else {
                child.get(key).map(String::as_str)
            };
            let value = value.filter(|value| !value.trim().is_empty()).map_or_else(
                || self.personal.join(folder).to_string_lossy().into_owned(),
                str::to_owned,
            );
            if is_windows {
                // Windows treats alternate spellings as the same variable.
                child.retain(|name, _| !name.eq_ignore_ascii_case(key));
            }
            child.insert(key.into(), value);
        }
        let git_home = self.personal.join(".gitconfig");
        let config = Path::new(&child["XDG_CONFIG_HOME"]);
        if !config.is_absolute()
            || (is_windows && lookup_env_ci(&child, "GIT_CONFIG_GLOBAL").is_some())
        {
            return child;
        }
        let git_xdg = config.join("git/config");
        // Keep Git's two-file precedence. A single config can use its original path,
        // which also resolves relative includes that leave the linked HOME.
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
        for branch in PROFILE_BRANCHES.iter().map(Path::new) {
            if !branch.as_os_str().is_empty()
                && (!matches!(metadata(&self.personal, branch), Ok(Some(meta)) if meta.is_dir())
                    || !matches!(metadata(&self.isolated, branch), Ok(Some(meta)) if meta.is_dir()))
            {
                continue;
            }
            for entry in fs::read_dir(self.isolated.join(branch))? {
                let entry = entry?;
                let relative = branch.join(entry.file_name());
                let kind = entry.file_type()?;
                if relative == Path::new(ONBOARDING_PATH) {
                    self.write_onboarding()?;
                    continue;
                }
                if relative == Path::new(SUMMARY_DB) {
                    if kind.is_file() {
                        self.write_summary_db(&entry.path())?;
                    }
                    continue;
                }
                if !(kind.is_file() || kind.is_dir())
                    || !linkable(&self.personal, &relative, kind)
                    || is_transient_entry(&relative)
                {
                    continue;
                }

                let before = self.initial.get(&relative);
                let target = self.personal.join(&relative);
                match metadata(&self.personal, &relative) {
                    Ok(Some(current))
                        if kind.is_file()
                            && current.is_file()
                            && before.is_some_and(|before| same_file(before, &current)) =>
                    {
                        if is_secret_persisted_agy_file(&relative) {
                            tighten_secret_file_permissions(&entry.path())?;
                        } else {
                            fs::set_permissions(entry.path(), current.permissions())?;
                        }
                        if !publish(&entry.path(), &target, before)? {
                            log_conflict(&relative);
                        }
                    }
                    Ok(None) if before.is_none() => {
                        if kind.is_dir() && !can_publish_directory(&self.isolated, &relative)? {
                            eprintln!(
                                "pdd-agy: kept new directory containing private entries in the session: {}",
                                redact_secrets(&relative.to_string_lossy(), &[])
                            );
                            continue;
                        }
                        if kind.is_file() && is_secret_persisted_agy_file(&relative) {
                            tighten_secret_file_permissions(&entry.path())?;
                        }
                        match publish(&entry.path(), &target, None) {
                            Err(error)
                                if error.kind() == io::ErrorKind::CrossesDevices
                                    && kind.is_dir() =>
                            {
                                eprintln!("pdd-agy: could not move new profile directory across filesystems: {}", redact_secrets(&relative.to_string_lossy(), &[]));
                            }
                            Ok(false) => log_conflict(&relative),
                            result => {
                                result?;
                            }
                        }
                    }
                    Ok(_) | Err(_) => log_conflict(&relative),
                }
            }
        }
        Ok(())
    }

    fn write_summary_db(&self, source: &Path) -> io::Result<()> {
        let relative = Path::new(SUMMARY_DB);
        let before = self.initial.get(relative);
        let target = self.personal.join(relative);
        match regular_file(&self.personal, relative) {
            Ok(Some(current)) if before.is_some_and(|before| same_file(before, &current)) => {
                fs::set_permissions(source, current.permissions())?;
                if !publish(source, &target, before)? {
                    log_conflict(relative);
                }
            }
            Ok(None) if before.is_none() => {
                if !publish(source, &target, None)? {
                    log_conflict(relative);
                }
            }
            Ok(_) | Err(_) => log_conflict(relative),
        }
        Ok(())
    }

    fn write_onboarding(&self) -> io::Result<()> {
        let relative = Path::new(ONBOARDING_PATH);
        let staged = match regular_file(&self.isolated, relative) {
            Ok(Some(_)) => read_file(&self.isolated.join(relative))?,
            _ => return Ok(()),
        };
        let current = match regular_file(&self.personal, relative) {
            Ok(current) => current,
            Err(error) if error.kind() == io::ErrorKind::InvalidInput => return Ok(()),
            Err(error) => return Err(error),
        };
        let target = self.personal.join(relative);
        if let (Some(previous), Some(current)) = (&self.onboarding, &current) {
            if !self
                .initial
                .get(relative)
                .is_some_and(|before| same_file(before, current))
            {
                log_conflict(relative);
                return Ok(());
            }
            if let Some(changed) = preserve_completed_onboarding(previous, Some(staged)) {
                if &changed != previous {
                    write_atomic_private(&target, &changed, 0o700, 0o600)
                        .map_err(io::Error::other)?;
                }
            }
        } else if self.onboarding.is_none() && current.is_none() {
            write_atomic_private(&target, &staged, 0o700, 0o600).map_err(io::Error::other)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_and_blank_xdg_values_default_to_canonical_personal_paths() {
        let temp = tempfile::tempdir().unwrap();
        let personal = temp.path().join("personal");
        fs::create_dir(&personal).unwrap();
        let profile = Profile::stage(&personal.join("."), &temp.path().join("session")).unwrap();
        let personal = personal.canonicalize().unwrap();

        for value in [None, Some(""), Some(" \t")] {
            let mut env = BTreeMap::new();
            if let Some(value) = value {
                for key in [
                    "XDG_DATA_HOME",
                    "XDG_CONFIG_HOME",
                    "XDG_CACHE_HOME",
                    "XDG_STATE_HOME",
                ] {
                    env.insert(key.into(), value.into());
                }
            }
            let child = profile.child_env(&env);
            for (key, path) in [
                ("XDG_DATA_HOME", ".local/share"),
                ("XDG_CONFIG_HOME", ".config"),
                ("XDG_CACHE_HOME", ".cache"),
                ("XDG_STATE_HOME", ".local/state"),
            ] {
                assert_eq!(Path::new(&child[key]), personal.join(path), "{key}");
            }
        }
    }

    #[test]
    fn explicit_xdg_values_are_preserved_verbatim() {
        let temp = tempfile::tempdir().unwrap();
        let profile =
            Profile::stage(&temp.path().join("personal"), &temp.path().join("session")).unwrap();
        let env = BTreeMap::from([
            ("XDG_DATA_HOME".into(), "data".into()),
            ("XDG_CONFIG_HOME".into(), "relative-config".into()),
            ("XDG_CACHE_HOME".into(), " cache ".into()),
            ("XDG_STATE_HOME".into(), "state".into()),
        ]);
        let child = profile.child_env(&env);
        for (key, value) in env {
            assert_eq!(child[&key], value, "{key}");
        }
    }

    #[test]
    fn windows_preserves_mixed_case_xdg_overrides_and_both_git_files() {
        let temp = tempfile::tempdir().unwrap();
        let personal = temp.path().join("personal");
        fs::create_dir(&personal).unwrap();
        fs::write(personal.join(".gitconfig"), "").unwrap();
        let custom = temp.path().join("custom");
        fs::create_dir_all(custom.join("git")).unwrap();
        fs::write(custom.join("git/config"), "").unwrap();
        let profile = Profile::stage(&personal, &temp.path().join("session")).unwrap();
        let mut env = BTreeMap::from([
            ("Xdg_Config_Home".into(), custom.to_str().unwrap().into()),
            ("xdg_data_home".into(), "explicit-data".into()),
            ("Xdg_Cache_Home".into(), "explicit-cache".into()),
            ("xdg_STATE_home".into(), "explicit-state".into()),
        ]);

        let child = profile.child_env_for_platform(&env, true);
        assert_eq!(Path::new(&child["XDG_CONFIG_HOME"]), custom);
        assert_eq!(child["XDG_DATA_HOME"], "explicit-data");
        assert_eq!(child["XDG_CACHE_HOME"], "explicit-cache");
        assert_eq!(child["XDG_STATE_HOME"], "explicit-state");
        assert!(!child.contains_key("GIT_CONFIG_GLOBAL"));
        for key in env.keys() {
            assert!(!child.contains_key(key), "{key}");
        }

        env.remove("Xdg_Config_Home");
        env.insert("Git_Config_Global".into(), "explicit-git-config".into());
        let child = profile.child_env_for_platform(&env, true);
        assert_eq!(child["Git_Config_Global"], "explicit-git-config");
        assert!(!child.contains_key("GIT_CONFIG_GLOBAL"));
    }

    #[test]
    fn windows_replaces_blank_mixed_case_xdg_values_and_uses_default_git_config() {
        let temp = tempfile::tempdir().unwrap();
        let personal = temp.path().join("personal");
        let git_dir = personal.join(".config/git");
        fs::create_dir_all(&git_dir).unwrap();
        fs::write(git_dir.join("config"), "").unwrap();
        let profile = Profile::stage(&personal, &temp.path().join("session")).unwrap();
        let env = BTreeMap::from([
            ("Xdg_Config_Home".into(), " \t".into()),
            ("xdg_data_home".into(), "".into()),
            ("Xdg_Cache_Home".into(), " ".into()),
            ("xdg_STATE_home".into(), "\t".into()),
        ]);

        let child = profile.child_env_for_platform(&env, true);
        let personal = personal.canonicalize().unwrap();
        assert_eq!(
            Path::new(&child["XDG_CONFIG_HOME"]),
            personal.join(".config")
        );
        assert_eq!(
            Path::new(&child["XDG_DATA_HOME"]),
            personal.join(".local/share")
        );
        assert_eq!(Path::new(&child["XDG_CACHE_HOME"]), personal.join(".cache"));
        assert_eq!(
            Path::new(&child["XDG_STATE_HOME"]),
            personal.join(".local/state")
        );
        assert_eq!(
            Path::new(&child["GIT_CONFIG_GLOBAL"]),
            personal.join(".config/git/config")
        );
        for key in env.keys() {
            assert!(!child.contains_key(key), "{key}");
        }
    }

    #[test]
    fn child_keeps_session_gemini_and_git_global_lookup() {
        let temp = tempfile::tempdir().unwrap();
        let personal = temp.path().join("personal");
        let isolated = temp.path().join("session");
        fs::create_dir_all(personal.join(".config/git")).unwrap();
        fs::create_dir_all(personal.join(TOKEN_PATH).parent().unwrap()).unwrap();
        fs::write(personal.join(TOKEN_PATH), "personal").unwrap();
        let profile = Profile::stage(&personal, &isolated).unwrap();
        let git_xdg = personal.canonicalize().unwrap().join(".config/git/config");
        let git_home = personal.canonicalize().unwrap().join(".gitconfig");
        let mut env = BTreeMap::from([("XDG_CONFIG_HOME".into(), " \t".into())]);

        assert!(!profile.child_env(&env).contains_key("GIT_CONFIG_GLOBAL"));
        fs::write(&git_xdg, "").unwrap();
        let child = profile.child_env(&env);
        assert_eq!(Path::new(&child["HOME"]), isolated);
        assert_eq!(Path::new(&child["USERPROFILE"]), isolated);
        let gemini = Path::new(&child["HOME"]).join(".gemini");
        assert!(fs::symlink_metadata(gemini).unwrap().is_dir());
        assert!(!isolated.join(TOKEN_PATH).exists());
        assert_eq!(Path::new(&child["GIT_CONFIG_GLOBAL"]), git_xdg);

        fs::write(&git_home, "").unwrap();
        assert!(!profile.child_env(&env).contains_key("GIT_CONFIG_GLOBAL"));
        fs::remove_file(&git_xdg).unwrap();
        assert_eq!(
            Path::new(&profile.child_env(&env)["GIT_CONFIG_GLOBAL"]),
            git_home
        );
        env.insert("GIT_CONFIG_GLOBAL".into(), "explicit-git-config".into());
        assert_eq!(
            profile.child_env(&env)["GIT_CONFIG_GLOBAL"],
            "explicit-git-config"
        );
    }

    #[test]
    fn stat_fingerprint_skips_unchanged_resume_reads_and_detects_rename_and_final_check() {
        let fp1 = ResumeFileFingerprint {
            dev: 1,
            ino: 500,
            mtime_sec: 1_700_000_000,
            mtime_nsec: 123,
            ctime_sec: 1_700_000_000,
            ctime_nsec: 123,
            len: 398_000,
        };
        let fp2 = ResumeFileFingerprint { ino: 501, ..fp1 };

        // Absent file skips even on force_final_check.
        assert_eq!(
            should_read_resume_index(None, None, true),
            ResumeReadDecision {
                should_read: false,
                reason: "file_absent",
            }
        );
        // Unchanged fingerprint skips read (zero idle I/O).
        assert_eq!(
            should_read_resume_index(Some(fp1), Some(fp1), false),
            ResumeReadDecision {
                should_read: false,
                reason: "unchanged",
            }
        );
        // Forced final check reads once on exit.
        assert_eq!(
            should_read_resume_index(Some(fp1), Some(fp1), true),
            ResumeReadDecision {
                should_read: true,
                reason: "forced_final",
            }
        );
        // Changed inode triggers read.
        assert_eq!(
            should_read_resume_index(Some(fp1), Some(fp2), false),
            ResumeReadDecision {
                should_read: true,
                reason: "changed",
            }
        );

        // End-to-end Profile::resume_index_if_changed on real filesystem!
        let temp = tempfile::tempdir().unwrap();
        let personal = temp.path().join("personal");
        let isolated = temp.path().join("session");
        fs::create_dir_all(personal.join(".gemini/antigravity-cli/cache")).unwrap();
        fs::write(
            personal.join(RESUME_PATH),
            r#"{"/work/repo":"conv-initial"}"#,
        )
        .unwrap();

        let profile = Profile::stage(&personal, &isolated).unwrap();
        let mut last_fp = profile.resume_index_fingerprint().unwrap();
        assert!(last_fp.is_some());

        // Idle poll with unchanged file returns None without reading.
        assert!(profile
            .resume_index_if_changed(&mut last_fp, false)
            .unwrap()
            .is_none());

        // Atomic rename replacement changes inode and triggers read.
        let tmp_file = isolated.join(".gemini/antigravity-cli/cache/last.tmp");
        fs::write(&tmp_file, r#"{"/work/repo":"conv-updated"}"#).unwrap();
        fs::rename(&tmp_file, isolated.join(RESUME_PATH)).unwrap();
        let updated = profile
            .resume_index_if_changed(&mut last_fp, false)
            .unwrap()
            .expect("rename must trigger read");
        assert_eq!(
            updated.get("/work/repo").map(String::as_str),
            Some("conv-updated")
        );

        // Next idle poll skips again.
        assert!(profile
            .resume_index_if_changed(&mut last_fp, false)
            .unwrap()
            .is_none());

        // Final check reads once on exit.
        let final_read = profile
            .resume_index_if_changed(&mut last_fp, true)
            .unwrap()
            .expect("forced final check must read");
        assert_eq!(
            final_read.get("/work/repo").map(String::as_str),
            Some("conv-updated")
        );

        // Verify new DATA_DIRS and direct cache directory symlinks.
        for rel in [
            ".gemini/antigravity-cli/media_cas",
            ".gemini/antigravity-cli/bin",
            ".gemini/antigravity-cli/builtin",
            ".gemini/antigravity/cache",
            ".gemini/config/cache",
        ] {
            assert!(
                fs::symlink_metadata(isolated.join(rel))
                    .unwrap()
                    .file_type()
                    .is_symlink(),
                "{rel} must be symlinked directly"
            );
        }
    }

    #[test]
    fn merge_does_not_split_aliases_when_originating_alias_was_externally_edited() {
        let dir = tempfile::tempdir().unwrap();
        let personal = dir.path().join("personal");
        let isolated = dir.path().join("isolated");
        let cache_dir = personal.join(".gemini/antigravity-cli/cache");
        fs::create_dir_all(&cache_dir).unwrap();
        let canonical = "/real/work/repo".to_string();
        let logical = "/link/work/repo".to_string();
        // Initial snapshot: both aliases point to conv-A.
        fs::write(
            personal.join(RESUME_PATH),
            serde_json::to_vec(&BTreeMap::from([
                (canonical.clone(), "conv-A".to_string()),
                (logical.clone(), "conv-A".to_string()),
            ]))
            .unwrap(),
        )
        .unwrap();
        let profile = Profile::stage(&personal, &isolated).unwrap();
        let previous = BTreeMap::from([
            (canonical.clone(), "conv-A".to_string()),
            (logical.clone(), "conv-A".to_string()),
        ]);

        // External process concurrently updates personal's logical key to conv-X while leaving canonical untouched at conv-A.
        fs::write(
            personal.join(RESUME_PATH),
            serde_json::to_vec(&BTreeMap::from([
                (canonical.clone(), "conv-A".to_string()),
                (logical.clone(), "conv-X".to_string()),
            ]))
            .unwrap(),
        )
        .unwrap();

        // Isolated agy updates the logical alias to conv-B.
        let latest = BTreeMap::from([
            (canonical.clone(), "conv-A".to_string()),
            (logical.clone(), "conv-B".to_string()),
        ]);
        // Initialize `expected_personal` identically to the production watcher (`agy.rs`)
        // from the launch snapshot so concurrent CAS loss is exercised under real watcher state.
        let mut expected_personal: BTreeMap<String, Option<String>> =
            [canonical.clone(), logical.clone()]
                .into_iter()
                .map(|k| (k.clone(), previous.get(&k).cloned()))
                .collect();
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &previous,
                    &latest,
                    &[canonical.clone(), logical.clone()],
                    Some("conv-B"),
                    &mut expected_personal,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );

        let merged: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(personal.join(RESUME_PATH)).unwrap()).unwrap();
        assert_eq!(
            merged.get(&logical).map(String::as_str),
            Some("conv-X"),
            "concurrent external edit to logical alias must be preserved"
        );
        assert_eq!(
            merged.get(&canonical).map(String::as_str),
            Some("conv-A"),
            "untouched canonical alias must NOT be split to conv-B when originating logical alias was externally edited to conv-X"
        );

        // Subsequent unrelated workspace write after CAS loss (watcher passes preferred=None
        // once last_reported_id == last_merged_id) must NOT resurrect stale conv-B onto canonical.
        let latest_unrelated = BTreeMap::from([
            (canonical.clone(), "conv-A".to_string()),
            (logical.clone(), "conv-B".to_string()),
            ("/other/repo".to_string(), "conv-other".to_string()),
        ]);
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &latest,
                    &latest_unrelated,
                    &[canonical.clone(), logical.clone()],
                    None,
                    &mut expected_personal,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );
        let after_unrelated: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(personal.join(RESUME_PATH)).unwrap()).unwrap();
        assert_eq!(
            after_unrelated.get(&logical).map(String::as_str),
            Some("conv-X")
        );
        assert_eq!(
            after_unrelated.get(&canonical).map(String::as_str),
            Some("conv-A"),
            "unrelated workspace write after CAS loss must not resurrect stale conv-B onto canonical"
        );
        assert_eq!(
            after_unrelated.get("/other/repo").map(String::as_str),
            Some("conv-other")
        );

        // Lexicographically earlier alias queuing deferred_expected for a later alias must NOT
        // overwrite the later alias's successful write in expected_personal.
        let a_key = "/a/ws".to_string();
        let z_key = "/z/ws".to_string();
        fs::write(
            personal.join(RESUME_PATH),
            serde_json::to_vec(&BTreeMap::from([
                (a_key.clone(), "conv-B".to_string()),
                (z_key.clone(), "conv-B".to_string()),
            ]))
            .unwrap(),
        )
        .unwrap();
        let prev_az = BTreeMap::from([
            (a_key.clone(), "conv-A".to_string()),
            (z_key.clone(), "conv-B".to_string()),
        ]);
        let latest_az_c = BTreeMap::from([
            (a_key.clone(), "conv-B".to_string()),
            (z_key.clone(), "conv-C".to_string()),
        ]);
        let mut exp_az: BTreeMap<String, Option<String>> = BTreeMap::new();
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &prev_az,
                    &latest_az_c,
                    &[a_key.clone(), z_key.clone()],
                    Some("conv-C"),
                    &mut exp_az,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );
        assert_eq!(
            exp_az.get(&z_key).and_then(|v| v.as_deref()),
            Some("conv-C"),
            "successful write to /z must win over deferred_expected from /a"
        );
        let latest_az_d = BTreeMap::from([
            (a_key.clone(), "conv-B".to_string()),
            (z_key.clone(), "conv-D".to_string()),
        ]);
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &latest_az_c,
                    &latest_az_d,
                    &[a_key.clone(), z_key.clone()],
                    Some("conv-D"),
                    &mut exp_az,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );
        let after_d: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(personal.join(RESUME_PATH)).unwrap()).unwrap();
        assert_eq!(
            after_d.get(&z_key).map(String::as_str),
            Some("conv-D"),
            "subsequent update to /z=conv-D must succeed against expected_personal=conv-C"
        );

        // Verify malformed personal JSON returns Retryable so callers retain `previous` and
        // succeed once the personal file becomes valid JSON again.
        fs::write(personal.join(RESUME_PATH), b"{not valid json").unwrap();
        let mut expected_malformed = BTreeMap::new();
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &previous,
                    &latest,
                    &[canonical.clone(), logical.clone()],
                    Some("conv-B"),
                    &mut expected_malformed,
                )
                .unwrap(),
            MergeResumeOutcome::Retryable,
            "malformed personal index must signal Retryable so caller retries with backoff"
        );
        fs::write(
            personal.join(RESUME_PATH),
            serde_json::to_vec(&BTreeMap::from([
                (canonical.clone(), "conv-A".to_string()),
                (logical.clone(), "conv-A".to_string()),
            ]))
            .unwrap(),
        )
        .unwrap();
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &previous,
                    &latest,
                    &[canonical.clone(), logical.clone()],
                    Some("conv-B"),
                    &mut expected_malformed,
                )
                .unwrap(),
            MergeResumeOutcome::Applied,
            "subsequent retry with retained previous must succeed once personal JSON recovers"
        );
        let recovered: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(personal.join(RESUME_PATH)).unwrap()).unwrap();
        assert_eq!(recovered.get(&logical).map(String::as_str), Some("conv-B"));
        assert_eq!(
            recovered.get(&canonical).map(String::as_str),
            Some("conv-B")
        );

        // Retry with newer conversation C on logical alias after failed B on canonical alias
        // must converge BOTH aliases to preferred_conversation (C), never obsolete B!
        fs::write(
            personal.join(RESUME_PATH),
            serde_json::to_vec(&BTreeMap::from([
                (canonical.clone(), "conv-A".to_string()),
                (logical.clone(), "conv-A".to_string()),
            ]))
            .unwrap(),
        )
        .unwrap();
        let latest_b_then_c = BTreeMap::from([
            (canonical.clone(), "conv-B".to_string()),
            (logical.clone(), "conv-C".to_string()),
        ]);
        let mut expected_pref = BTreeMap::new();
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &previous,
                    &latest_b_then_c,
                    &[canonical.clone(), logical.clone()],
                    Some("conv-C"),
                    &mut expected_pref,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );
        let merged_pref: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(personal.join(RESUME_PATH)).unwrap()).unwrap();
        assert_eq!(
            merged_pref.get(&canonical).map(String::as_str),
            Some("conv-C"),
            "canonical alias must converge to preferred latest reported ID conv-C, not obsolete conv-B"
        );
        assert_eq!(
            merged_pref.get(&logical).map(String::as_str),
            Some("conv-C")
        );

        // Reversal after blocked merges: A/A -> B/A -> B/C -> B/A with preferred_conversation = A
        // must converge BOTH aliases back to A (never persisting obsolete intermediate B!).
        fs::write(
            personal.join(RESUME_PATH),
            serde_json::to_vec(&BTreeMap::from([
                (canonical.clone(), "conv-A".to_string()),
                (logical.clone(), "conv-A".to_string()),
            ]))
            .unwrap(),
        )
        .unwrap();
        let latest_reversed_to_a = BTreeMap::from([
            (canonical.clone(), "conv-B".to_string()),
            (logical.clone(), "conv-A".to_string()),
        ]);
        let mut expected_rev = BTreeMap::new();
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &previous,
                    &latest_reversed_to_a,
                    &[canonical.clone(), logical.clone()],
                    Some("conv-A"),
                    &mut expected_rev,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );
        let merged_rev: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(personal.join(RESUME_PATH)).unwrap()).unwrap();
        assert_eq!(
            merged_rev.get(&canonical).map(String::as_str),
            Some("conv-A"),
            "reversal back to conv-A must NOT persist obsolete intermediate conv-B"
        );
        assert_eq!(merged_rev.get(&logical).map(String::as_str), Some("conv-A"));

        // Post-merge reversal where `latest == previous` (both `(A, B)`) after step 2 merged
        // `(B, B)` into personal and step 3 `(C, B)` was blocked, then step 4 reversed back to
        // `(A, B)` with preferred_conversation = A -> must reconcile personal back to `(A, A)`!
        fs::write(
            personal.join(RESUME_PATH),
            serde_json::to_vec(&BTreeMap::from([
                (canonical.clone(), "conv-B".to_string()),
                (logical.clone(), "conv-B".to_string()),
            ]))
            .unwrap(),
        )
        .unwrap();
        let prev_after_step2 = BTreeMap::from([
            (canonical.clone(), "conv-B".to_string()),
            (logical.clone(), "conv-A".to_string()),
        ]);
        let mut expected_after_step2 = BTreeMap::from([
            (canonical.clone(), Some("conv-B".to_string())),
            (logical.clone(), Some("conv-B".to_string())),
        ]);
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &prev_after_step2,
                    &prev_after_step2,
                    &[logical.clone(), canonical.clone()],
                    Some("conv-A"),
                    &mut expected_after_step2,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );
        let merged_post_rev: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(personal.join(RESUME_PATH)).unwrap()).unwrap();
        assert_eq!(
            merged_post_rev.get(&logical).map(String::as_str),
            Some("conv-A")
        );
        assert_eq!(
            merged_post_rev.get(&canonical).map(String::as_str),
            Some("conv-A")
        );

        // Production-initialized watcher regression: Launch snapshot `(A, X)`, external window
        // updates personal to `(X, X)`, isolated updates logical `A -> B` (losing CAS against X).
        // Must preserve personal `(X, X)` without splitting canonical to `B`!
        let prev_ax = BTreeMap::from([
            (logical.clone(), "conv-A".to_string()),
            (canonical.clone(), "conv-X".to_string()),
        ]);
        let latest_bx = BTreeMap::from([
            (logical.clone(), "conv-B".to_string()),
            (canonical.clone(), "conv-X".to_string()),
        ]);
        fs::write(
            personal.join(RESUME_PATH),
            serde_json::to_vec(&BTreeMap::from([
                (logical.clone(), "conv-X".to_string()),
                (canonical.clone(), "conv-X".to_string()),
            ]))
            .unwrap(),
        )
        .unwrap();
        let mut expected_ax: BTreeMap<String, Option<String>> =
            [logical.clone(), canonical.clone()]
                .into_iter()
                .map(|k| (k.clone(), prev_ax.get(&k).cloned()))
                .collect();
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &prev_ax,
                    &latest_bx,
                    &[logical.clone(), canonical.clone()],
                    Some("conv-B"),
                    &mut expected_ax,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );
        let merged_ax: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(personal.join(RESUME_PATH)).unwrap()).unwrap();
        assert_eq!(
            merged_ax.get(&logical).map(String::as_str),
            Some("conv-X"),
            "CAS-losing logical update must preserve external conv-X"
        );
        assert_eq!(
            merged_ax.get(&canonical).map(String::as_str),
            Some("conv-X"),
            "CAS-losing logical update must NOT overwrite sibling canonical alias to conv-B"
        );

        // Window 2 starts at A, Window 1 persists X, Window 2 resumes X and then starts Y ->
        // expected_personal advances to X on resume so Y is persisted cleanly.
        let mut expected2 = BTreeMap::new();
        fs::write(
            personal.join(RESUME_PATH),
            serde_json::to_vec(&BTreeMap::from([
                (canonical.clone(), "conv-X".to_string()),
                (logical.clone(), "conv-X".to_string()),
            ]))
            .unwrap(),
        )
        .unwrap();
        let resume_x = BTreeMap::from([
            (canonical.clone(), "conv-X".to_string()),
            (logical.clone(), "conv-A".to_string()),
        ]);
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &previous,
                    &resume_x,
                    &[canonical.clone(), logical.clone()],
                    Some("conv-X"),
                    &mut expected2,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );
        let start_y = BTreeMap::from([
            (canonical.clone(), "conv-Y".to_string()),
            (logical.clone(), "conv-A".to_string()),
        ]);
        assert_eq!(
            profile
                .merge_resume_index_with_aliases(
                    &resume_x,
                    &start_y,
                    &[canonical.clone(), logical.clone()],
                    Some("conv-Y"),
                    &mut expected2,
                )
                .unwrap(),
            MergeResumeOutcome::Applied
        );
        let merged2: BTreeMap<String, String> =
            serde_json::from_slice(&fs::read(personal.join(RESUME_PATH)).unwrap()).unwrap();
        assert_eq!(
            merged2.get(&canonical).map(String::as_str),
            Some("conv-Y"),
            "Window 2 starting conv-Y after resuming Window 1's conv-X must persist conv-Y"
        );
        assert_eq!(
            merged2.get(&logical).map(String::as_str),
            Some("conv-Y"),
            "equivalent alias at conv-X must also reconcile to conv-Y"
        );

        // On a fresh personal home without `last_conversations.json`, `write_back()` keeps
        // `RESUME_PATH` private and never publishes an isolated `last_conversations.json`
        // (updates happen solely via interactive `merge_resume_index_with_aliases`).
        let fresh_dir = tempfile::tempdir().unwrap();
        let fresh_personal = fresh_dir.path().join("personal");
        let fresh_isolated = fresh_dir.path().join("isolated");
        fs::create_dir_all(fresh_personal.join(".gemini/antigravity-cli/cache")).unwrap();
        let fresh_profile = Profile::stage(&fresh_personal, &fresh_isolated).unwrap();
        fs::write(
            fresh_isolated.join(RESUME_PATH),
            r#"{"/work/repo":"conv-ephemeral-new"}"#,
        )
        .unwrap();
        fresh_profile.write_back().unwrap();
        assert!(
            !fresh_personal.join(RESUME_PATH).exists(),
            "write_back must keep RESUME_PATH private and never publish personal last_conversations.json"
        );
    }

    #[test]
    fn merge_resume_index_cas_retry_preserves_external_other_workspace_writes() {
        let dir = tempfile::tempdir().unwrap();
        let personal = dir.path().join("personal");
        let isolated = dir.path().join("isolated");
        let resume_dir = personal.join(".gemini/antigravity-cli/cache");
        fs::create_dir_all(&resume_dir).unwrap();
        fs::write(
            personal.join(RESUME_PATH),
            r#"{"/work/repo-a":"conv-a1","/work/repo-b":"conv-b1"}"#,
        )
        .unwrap();
        let profile = Profile::stage(&personal, &isolated).unwrap();
        let previous = BTreeMap::from([
            ("/work/repo-a".to_string(), "conv-a1".to_string()),
            ("/work/repo-b".to_string(), "conv-b1".to_string()),
        ]);
        // Inject a REAL concurrent replacement during attempt 0 (between read and install) so
        // `install_replacement` genuinely returns `Ok(false)` and attempt 1 retries and succeeds!
        let target = personal.join(RESUME_PATH);
        let latest = BTreeMap::from([
            ("/work/repo-a".to_string(), "conv-a2".to_string()),
            ("/work/repo-b".to_string(), "conv-b1".to_string()),
        ]);
        let mut expected = BTreeMap::new();
        let mut attempts_seen = 0usize;
        let outcome = profile
            .merge_resume_index_with_aliases_hook(
                &previous,
                &latest,
                &["/work/repo-a".to_string()],
                Some("conv-a2"),
                &mut expected,
                |attempt| {
                    attempts_seen += 1;
                    if attempt == 0 {
                        let tmp_ext = target.with_file_name(".ext.tmp");
                        fs::write(
                            &tmp_ext,
                            r#"{"/work/repo-a":"conv-a1","/work/repo-b":"conv-b2-stock","/work/repo-c":"conv-c1"}"#,
                        )
                        .unwrap();
                        fs::rename(&tmp_ext, &target).unwrap();
                    }
                },
            )
            .unwrap();
        assert_eq!(outcome, MergeResumeOutcome::Applied);
        assert_eq!(
            attempts_seen, 2,
            "CAS retry loop must genuinely reject stale attempt 0 and succeed on retry attempt 1"
        );
        let merged = read_resume_index(&personal).unwrap().unwrap();
        assert_eq!(
            merged.get("/work/repo-a").map(String::as_str),
            Some("conv-a2")
        );
        assert_eq!(
            merged.get("/work/repo-b").map(String::as_str),
            Some("conv-b2-stock")
        );
        assert_eq!(
            merged.get("/work/repo-c").map(String::as_str),
            Some("conv-c1")
        );

        // Symlinked personal `.gemini` must return PermanentSkip immediately (keeping watcher idle).
        #[cfg(unix)]
        {
            let sym_dir = tempfile::tempdir().unwrap();
            let sym_personal = sym_dir.path().join("personal");
            let sym_isolated = sym_dir.path().join("isolated");
            let sym_target = sym_dir.path().join("real-gemini");
            fs::create_dir_all(&sym_personal).unwrap();
            fs::create_dir_all(sym_target.join("antigravity-cli/cache")).unwrap();
            std::os::unix::fs::symlink(&sym_target, sym_personal.join(".gemini")).unwrap();
            let sym_profile = Profile::stage(&sym_personal, &sym_isolated).unwrap();
            let mut sym_expected = BTreeMap::new();
            assert_eq!(
                sym_profile
                    .merge_resume_index_with_aliases(
                        &previous,
                        &latest,
                        &["/work/repo-a".to_string()],
                        Some("conv-a2"),
                        &mut sym_expected,
                    )
                    .unwrap(),
                MergeResumeOutcome::PermanentSkip,
                "symlinked ~/.gemini must return PermanentSkip so watcher never spins"
            );
        }
    }

    #[test]
    fn oauth_creds_json_is_excluded_directly_and_via_indirect_symlinks() {
        let temp = tempfile::tempdir().unwrap();
        let personal = temp.path().join("personal");
        let isolated = temp.path().join("session");
        let gemini = personal.join(".gemini");
        fs::create_dir_all(&gemini).unwrap();
        fs::write(
            gemini.join("oauth_creds.json"),
            r#"{"refresh_token":"secret"}"#,
        )
        .unwrap();
        fs::write(gemini.join("settings.json"), r#"{"theme":"dark"}"#).unwrap();

        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(
                gemini.join("oauth_creds.json"),
                gemini.join("indirect-creds-link.json"),
            )
            .unwrap();
            std::os::unix::fs::symlink(
                gemini.join("oauth_creds.json"),
                personal.join("home-creds-link.json"),
            )
            .unwrap();
        }

        let _profile = Profile::stage(&personal, &isolated).unwrap();
        assert!(isolated.join(".gemini/settings.json").exists());
        assert!(fs::symlink_metadata(isolated.join(".gemini/oauth_creds.json")).is_err());
        #[cfg(unix)]
        {
            assert!(
                fs::symlink_metadata(isolated.join(".gemini/indirect-creds-link.json")).is_err()
            );
            assert!(fs::symlink_metadata(isolated.join("home-creds-link.json")).is_err());
        }
    }
}
