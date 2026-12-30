// Prompt: prompts/cli/project-setup.prompt.md

use super::block_check::{has_git_ancestor, inspect_pdd_block_bytes, BlockState};
use super::{instruction_content, END, START};
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Read, Seek, Write};
use std::path::{Path, PathBuf};

type Failure = (String, &'static str);
const FILE_FIX: &str = "Use a regular instruction file you own.";
const LINK_FIX: &str = "Repair the symbolic link to point to a regular file you own.";
const ACCESS_FIX: &str = "Check permissions on the instruction file and its directory.";
const DRIFT_FIX: &str = "Close other writers for this file and retry.";

fn access(error: io::Error) -> Failure {
    (error.to_string(), ACCESS_FIX)
}

fn drift() -> Failure {
    (
        "instruction file changed during setup".to_owned(),
        DRIFT_FIX,
    )
}

fn check_metadata(file: &File) -> Result<(), Failure> {
    let metadata = file.metadata().map_err(access)?;
    if !metadata.is_file() || is_reparse_point(&metadata) {
        return Err(("target is not a regular file".to_owned(), FILE_FIX));
    }
    if !global_instruction_owned_by_user(file, &metadata).map_err(access)? {
        return Err((
            "target file is not owned by the current user".to_owned(),
            "Use an instruction file you own.",
        ));
    }
    Ok(())
}

// Resolve the existing prefix before adding missing directories. Each platform
// opens or creates the remaining directory entries under its protected parent.
fn resolve_missing_parent(parent: &Path) -> io::Result<PathBuf> {
    match fs::canonicalize(parent) {
        Ok(path) => Ok(path),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            match (parent.parent(), parent.file_name()) {
                (Some(ancestor), Some(name)) => Ok(resolve_missing_parent(ancestor)?.join(name)),
                _ => Err(error),
            }
        }
        Err(error) => Err(error),
    }
}

pub(super) fn update(path: &Path) -> Result<bool, Failure> {
    let entry = match fs::symlink_metadata(path) {
        Ok(entry) => Some(entry),
        Err(error) if error.kind() == io::ErrorKind::NotFound => None,
        Err(error) => return Err((format!("cannot inspect target: {error}"), ACCESS_FIX)),
    };
    let name = path
        .file_name()
        .expect("global instructions have a file name");
    let parent = path.parent().expect("global instructions have a parent");
    let (directory_path, target_name) = match &entry {
        Some(entry) => {
            let target = fs::canonicalize(path).map_err(|error| {
                if entry.is_symlink() && error.kind() == io::ErrorKind::NotFound {
                    ("dangling symbolic link".to_owned(), LINK_FIX)
                } else {
                    (format!("cannot resolve target: {error}"), LINK_FIX)
                }
            })?;
            let metadata = fs::symlink_metadata(&target).map_err(access)?;
            if !metadata.is_file() || is_reparse_point(&metadata) {
                return Err(("target is not a regular file".to_owned(), FILE_FIX));
            }
            (
                target
                    .parent()
                    .expect("regular files have a parent")
                    .to_path_buf(),
                target
                    .file_name()
                    .expect("regular files have a name")
                    .to_os_string(),
            )
        }
        None => (
            resolve_missing_parent(parent).map_err(access)?,
            name.to_os_string(),
        ),
    };
    let directory = Directory::open(&directory_path, entry.is_none()).map_err(access)?;

    if entry.is_none() {
        if !path_matches(parent, directory.handle()) {
            return Err(drift());
        }
        let content = instruction_content(&[]).expect("empty instructions have valid markers");
        return create(&directory, &target_name, &content).map(|()| true);
    }

    let mut original = directory
        .open_file(&target_name, FileAccess::Read)
        .map_err(access)?;
    check_metadata(&original)?;
    let mut old = Vec::new();
    original.read_to_end(&mut old).map_err(access)?;
    let content = instruction_content(&old).ok_or_else(|| {
        (
            format!(
                "malformed_markers: expected exactly one {START} line followed by one {END} line"
            ),
            "Repair the marker pair or remove all managed marker lines.",
        )
    })?;
    if !path_matches(path, &original) {
        return Err(drift());
    }
    if content == old {
        return Ok(false);
    }
    let mut writer = directory
        .open_file(&target_name, FileAccess::Update)
        .map_err(access)?;
    commit(path, &original, &mut writer, &old, &content).map(|()| true)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum RefreshOutcome {
    Updated,
    Unchanged,
    Skipped,
}

/// Safely refresh ONLY an existing regular global file owned by the current user that already
/// contains a `<!-- pdd:start -->`...`<!-- pdd:end -->` span. Never creates files or directories,
/// never modifies files without markers, and never touches non-regular or foreign-owned files.
pub(super) fn refresh_existing(path: &Path) -> Result<RefreshOutcome, Failure> {
    if fs::symlink_metadata(path).is_err() {
        return Ok(RefreshOutcome::Skipped);
    }
    let Ok(target) = fs::canonicalize(path) else {
        return Ok(RefreshOutcome::Skipped);
    };
    let Ok(metadata) = fs::symlink_metadata(&target) else {
        return Ok(RefreshOutcome::Skipped);
    };
    if !metadata.is_file() || is_reparse_point(&metadata) {
        return Ok(RefreshOutcome::Skipped);
    }
    let (Some(directory_path), Some(target_name)) = (target.parent(), target.file_name()) else {
        return Ok(RefreshOutcome::Skipped);
    };
    // Never write into any Git repository worktree (e.g. a symlink into a repo or nested $HOME).
    if has_git_ancestor(directory_path) {
        return Ok(RefreshOutcome::Skipped);
    }
    let Ok(directory) = Directory::open(directory_path, false) else {
        return Ok(RefreshOutcome::Skipped);
    };
    let Ok(mut original) = directory.open_file(target_name, FileAccess::Read) else {
        return Ok(RefreshOutcome::Skipped);
    };
    if check_metadata(&original).is_err() {
        return Ok(RefreshOutcome::Skipped);
    }
    let mut old = Vec::new();
    original.read_to_end(&mut old).map_err(access)?;
    match inspect_pdd_block_bytes(&old) {
        BlockState::Absent => return Ok(RefreshOutcome::Skipped),
        BlockState::Current => return Ok(RefreshOutcome::Unchanged),
        BlockState::Malformed => {
            return Err((
                format!(
                    "malformed_markers: expected exactly one {START} line followed by one {END} line"
                ),
                "Repair the marker pair or remove all managed marker lines.",
            ));
        }
        BlockState::Stale { .. } => {}
    }
    let Some(content) = instruction_content(&old) else {
        return Err((
            format!(
                "malformed_markers: expected exactly one {START} line followed by one {END} line"
            ),
            "Repair the marker pair or remove all managed marker lines.",
        ));
    };
    if !path_matches(path, &original) {
        return Err(drift());
    }
    if content == old {
        return Ok(RefreshOutcome::Unchanged);
    }
    let mut writer = directory
        .open_file(target_name, FileAccess::Update)
        .map_err(access)?;
    commit(path, &original, &mut writer, &old, &content).map(|()| RefreshOutcome::Updated)
}

fn create(directory: &Directory, name: &OsStr, content: &[u8]) -> Result<(), Failure> {
    let mut file = directory
        .open_file(name, FileAccess::Create)
        .map_err(|error| {
            if error.kind() == io::ErrorKind::AlreadyExists {
                drift()
            } else {
                access(error)
            }
        })?;
    file.write_all(content).map_err(access)
}

fn commit(
    path: &Path,
    original: &File,
    writer: &mut File,
    old: &[u8],
    content: &[u8],
) -> Result<(), Failure> {
    // Windows denies competing writers and deletion when opening the writer.
    // Unix locks cooperate with other setup runs. The open handle always keeps
    // this write away from a replacement, even if a rename occurs after the check.
    // Explicitly unlock on return so a concurrent Unix fork cannot hold the flock past drop.
    #[cfg(unix)]
    {
        writer.try_lock().map_err(|error| {
            let error: io::Error = error.into();
            (format!("cannot lock instruction file: {error}"), DRIFT_FIX)
        })?;
        let result = commit_locked(path, original, writer, old, content);
        let _ = writer.unlock();
        result
    }
    #[cfg(not(unix))]
    commit_locked(path, original, writer, old, content)
}

fn commit_locked(
    path: &Path,
    original: &File,
    writer: &mut File,
    old: &[u8],
    content: &[u8],
) -> Result<(), Failure> {
    if identity(original).map_err(access)? != identity(writer).map_err(access)? {
        return Err(drift());
    }
    check_metadata(writer)?;
    if !path_matches(path, writer) {
        return Err(drift());
    }
    let mut current = Vec::new();
    writer.read_to_end(&mut current).map_err(access)?;
    if current != old {
        return Err(drift());
    }

    if let Err(error) = write_contents(writer, content) {
        return match write_contents(writer, old) {
            Ok(()) => Err(access(error)),
            Err(restore) => Err((
                format!(
                    "write failed: {error}. Could not restore the original contents: {restore}"
                ),
                "Restore the instruction file from your copy before retrying.",
            )),
        };
    }
    Ok(())
}

fn write_contents(file: &mut File, contents: &[u8]) -> io::Result<()> {
    file.rewind()?;
    file.write_all(contents)?;
    file.set_len(contents.len() as u64)
}

#[derive(Clone, Copy)]
enum FileAccess {
    Read,
    Update,
    Create,
}

#[cfg(unix)]
struct Directory(File);

#[cfg(unix)]
impl Directory {
    fn open(path: &Path, create: bool) -> io::Result<Self> {
        use rustix::fs::{mkdirat, openat, Mode, OFlags};
        use std::path::Component;

        let mut directory = File::open("/")?;
        let flags = OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        #[cfg(any(target_os = "linux", target_os = "android"))]
        let flags = flags | OFlags::PATH;
        #[cfg(not(any(target_os = "linux", target_os = "android")))]
        let flags = flags | OFlags::RDONLY;
        for part in path.components() {
            let name = match part {
                Component::RootDir => continue,
                Component::Normal(name) => name,
                _ => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "invalid directory path",
                    ))
                }
            };
            let child = match openat(&directory, name, flags, Mode::empty()) {
                Err(rustix::io::Errno::NOENT) if create => {
                    match mkdirat(&directory, name, Mode::from_raw_mode(0o777)) {
                        Ok(()) | Err(rustix::io::Errno::EXIST) => {}
                        Err(error) => return Err(error.into()),
                    }
                    openat(&directory, name, flags, Mode::empty())?
                }
                other => other?,
            };
            directory = child.into();
        }
        Ok(Self(directory))
    }

    fn handle(&self) -> &File {
        &self.0
    }

    fn open_file(&self, name: &OsStr, access: FileAccess) -> io::Result<File> {
        use rustix::fs::{openat, statat, AtFlags, FileType, Mode, OFlags};
        let flags = match access {
            FileAccess::Read | FileAccess::Update => {
                let stat = statat(self.handle(), name, AtFlags::SYMLINK_NOFOLLOW)?;
                if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "target is not a regular file",
                    ));
                }
                if matches!(access, FileAccess::Read) {
                    OFlags::RDONLY
                } else {
                    OFlags::RDWR
                }
            }
            FileAccess::Create => OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL,
        };
        Ok(openat(
            self.handle(),
            name,
            flags | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK,
            Mode::from_raw_mode(0o644),
        )?
        .into())
    }
}

#[cfg(unix)]
fn identity(file: &File) -> io::Result<(u64, u64)> {
    use std::os::unix::fs::MetadataExt;
    let meta = file.metadata()?;
    Ok((meta.dev(), meta.ino()))
}

#[cfg(unix)]
fn path_matches(path: &Path, file: &File) -> bool {
    use std::os::unix::fs::MetadataExt;
    fs::metadata(path)
        .and_then(|meta| Ok((meta.dev(), meta.ino()) == identity(file)?))
        .unwrap_or(false)
}

#[cfg(unix)]
fn is_reparse_point(_: &fs::Metadata) -> bool {
    false
}

#[cfg(windows)]
struct Directory {
    path: PathBuf,
    ancestors: Vec<File>,
}

#[cfg(windows)]
impl Directory {
    fn open(path: &Path, create: bool) -> io::Result<Self> {
        use std::os::windows::fs::OpenOptionsExt;
        use windows_sys::Win32::Storage::FileSystem::{
            FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OPEN_REPARSE_POINT, FILE_READ_ATTRIBUTES,
            FILE_SHARE_READ, FILE_TRAVERSE,
        };

        let mut ancestors = Vec::new();
        let parents: Vec<_> = path.ancestors().filter(|path| path.has_root()).collect();
        for parent in parents.into_iter().rev() {
            let mut options = File::options();
            options
                // Attribute-only opens do not enforce sharing restrictions.
                .access_mode(FILE_TRAVERSE | FILE_READ_ATTRIBUTES)
                .share_mode(FILE_SHARE_READ)
                .custom_flags(FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT);
            let directory = match options.open(parent) {
                Err(error) if create && error.kind() == io::ErrorKind::NotFound => {
                    match fs::create_dir(parent) {
                        Ok(()) => {}
                        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
                        Err(error) => return Err(error),
                    }
                    options.open(parent)?
                }
                other => other?,
            };
            let meta = directory.metadata()?;
            if !meta.is_dir() || is_reparse_point(&meta) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "directory changed during setup",
                ));
            }
            // Keep each ancestor open without delete or write sharing so the
            // absolute path stays attached to these directories during commit.
            ancestors.push(directory);
        }
        Ok(Self {
            path: path.to_path_buf(),
            ancestors,
        })
    }

    fn handle(&self) -> &File {
        self.ancestors
            .last()
            .expect("canonical directory has a root")
    }

    fn open_file(&self, name: &OsStr, access: FileAccess) -> io::Result<File> {
        use std::os::windows::fs::OpenOptionsExt;
        use windows_sys::Win32::Storage::FileSystem::{
            FILE_FLAG_OPEN_REPARSE_POINT, FILE_SHARE_READ,
        };

        let mut options = File::options();
        options.custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
        match access {
            FileAccess::Read => options.read(true),
            FileAccess::Update => options.read(true).write(true).share_mode(FILE_SHARE_READ),
            FileAccess::Create => options
                .write(true)
                .create_new(true)
                .share_mode(FILE_SHARE_READ),
        };
        options.open(self.path.join(name))
    }
}

#[cfg(windows)]
fn identity(file: &File) -> io::Result<(u64, [u8; 16])> {
    use std::mem::size_of;
    use std::os::windows::io::AsRawHandle;
    use windows_sys::Win32::Storage::FileSystem::{
        FileIdInfo, GetFileInformationByHandleEx, FILE_ID_INFO,
    };

    let mut info = FILE_ID_INFO::default();
    // The call writes FileIdInfo into the correctly sized FILE_ID_INFO buffer.
    if unsafe {
        GetFileInformationByHandleEx(
            file.as_raw_handle(),
            FileIdInfo,
            (&mut info as *mut FILE_ID_INFO).cast(),
            size_of::<FILE_ID_INFO>() as u32,
        )
    } == 0
    {
        return Err(io::Error::last_os_error());
    }
    Ok((info.VolumeSerialNumber, info.FileId.Identifier))
}

#[cfg(windows)]
fn path_matches(path: &Path, file: &File) -> bool {
    use std::os::windows::fs::OpenOptionsExt;
    use windows_sys::Win32::Storage::FileSystem::{
        FILE_FLAG_BACKUP_SEMANTICS, FILE_READ_ATTRIBUTES,
    };
    File::options()
        .access_mode(FILE_READ_ATTRIBUTES)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
        .open(path)
        .and_then(|current| Ok(identity(&current)? == identity(file)?))
        .unwrap_or(false)
}

#[cfg(windows)]
fn is_reparse_point(metadata: &fs::Metadata) -> bool {
    use std::os::windows::fs::MetadataExt;
    use windows_sys::Win32::Storage::FileSystem::FILE_ATTRIBUTE_REPARSE_POINT;
    metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0
}

#[cfg(unix)]
fn global_instruction_owned_by_user(_: &fs::File, metadata: &fs::Metadata) -> io::Result<bool> {
    use std::os::unix::fs::MetadataExt;
    Ok(metadata.uid() == pdd_infra::fs_safe::current_uid())
}

#[cfg(windows)]
pub(crate) fn global_instruction_owned_by_user(
    file: &fs::File,
    _: &fs::Metadata,
) -> io::Result<bool> {
    use std::mem::size_of;
    use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};
    use std::ptr::null_mut;
    use windows_sys::Win32::Foundation::{LocalFree, ERROR_SUCCESS};
    use windows_sys::Win32::Security::Authorization::{GetSecurityInfo, SE_FILE_OBJECT};
    use windows_sys::Win32::Security::{
        EqualSid, GetTokenInformation, TokenUser, OWNER_SECURITY_INFORMATION,
        SECURITY_MAX_SID_SIZE, TOKEN_QUERY, TOKEN_USER,
    };
    use windows_sys::Win32::System::Threading::{GetCurrentProcess, OpenProcessToken};

    let mut token = null_mut();
    // The token is owned by this function and the descriptor is freed after comparing the SIDs.
    unsafe {
        if OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &mut token) == 0 {
            return Err(io::Error::last_os_error());
        }
        let token = OwnedHandle::from_raw_handle(token);
        let words =
            (size_of::<TOKEN_USER>() + SECURITY_MAX_SID_SIZE as usize).div_ceil(size_of::<usize>());
        let mut storage = vec![0usize; words];
        let mut length = 0;
        if GetTokenInformation(
            token.as_raw_handle(),
            TokenUser,
            storage.as_mut_ptr().cast(),
            (words * size_of::<usize>()) as u32,
            &mut length,
        ) == 0
        {
            return Err(io::Error::last_os_error());
        }

        let mut owner = null_mut();
        let mut descriptor = null_mut();
        let status = GetSecurityInfo(
            file.as_raw_handle(),
            SE_FILE_OBJECT,
            OWNER_SECURITY_INFORMATION,
            &mut owner,
            null_mut(),
            null_mut(),
            null_mut(),
            &mut descriptor,
        );
        if status != ERROR_SUCCESS {
            return Err(io::Error::from_raw_os_error(status as i32));
        }
        let user = &*storage.as_ptr().cast::<TOKEN_USER>();
        let owned = !owner.is_null() && EqualSid(owner, user.User.Sid) != 0;
        LocalFree(descriptor);
        Ok(owned)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replacement_after_read_is_left_intact() {
        let temp = tempfile::tempdir().unwrap();
        let parent = temp.path().canonicalize().unwrap();
        let name = OsStr::new("AGENTS.md");
        let path = parent.join(name);
        let backup = parent.join("original.md");
        fs::write(&path, "original").unwrap();
        let directory = Directory::open(&parent, false).unwrap();
        let original = directory.open_file(name, FileAccess::Read).unwrap();

        fs::rename(&path, &backup).unwrap();
        fs::write(&path, "replacement").unwrap();
        let mut writer = directory.open_file(name, FileAccess::Update).unwrap();
        assert_eq!(
            commit(&path, &original, &mut writer, b"original", b"new"),
            Err(drift())
        );
        assert_eq!(fs::read(&path).unwrap(), b"replacement");
        assert_eq!(fs::read(&backup).unwrap(), b"original");
    }

    #[test]
    fn edit_after_read_is_left_intact() {
        let temp = tempfile::tempdir().unwrap();
        let parent = temp.path().canonicalize().unwrap();
        let name = OsStr::new("AGENTS.md");
        let path = parent.join(name);
        fs::write(&path, "first").unwrap();
        let directory = Directory::open(&parent, false).unwrap();
        let original = directory.open_file(name, FileAccess::Read).unwrap();

        fs::write(&path, "later").unwrap();
        let mut writer = directory.open_file(name, FileAccess::Update).unwrap();
        assert_eq!(
            commit(&path, &original, &mut writer, b"first", b"new"),
            Err(drift())
        );
        assert_eq!(fs::read(&path).unwrap(), b"later");
    }

    #[test]
    fn newly_created_instruction_file_is_not_replaced() {
        let temp = tempfile::tempdir().unwrap();
        let parent = temp.path().canonicalize().unwrap();
        let name = OsStr::new("AGENTS.md");
        let directory = Directory::open(&parent, false).unwrap();

        fs::write(parent.join(name), "created by the editor").unwrap();
        assert_eq!(create(&directory, name, b"new"), Err(drift()));
        assert_eq!(
            fs::read(parent.join(name)).unwrap(),
            b"created by the editor"
        );
    }

    #[cfg(windows)]
    #[test]
    fn open_ancestor_blocks_parent_rename() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let parent = root.join("config");
        let moved = root.join("moved");
        fs::create_dir_all(parent.join("agent")).unwrap();

        let directory = Directory::open(&parent.join("agent"), false).unwrap();
        assert!(fs::rename(&parent, &moved).is_err());

        drop(directory);
        fs::rename(&parent, &moved).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn redirected_parent_after_open_leaves_both_files_intact() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().canonicalize().unwrap();
        let parent = root.join("config");
        let moved = root.join("moved");
        let name = OsStr::new("AGENTS.md");
        let path = parent.join(name);
        fs::create_dir(&parent).unwrap();
        fs::write(&path, "original").unwrap();
        let directory = Directory::open(&parent, false).unwrap();
        let original = directory.open_file(name, FileAccess::Read).unwrap();
        let mut writer = directory.open_file(name, FileAccess::Update).unwrap();

        fs::rename(&parent, &moved).unwrap();
        fs::create_dir(&parent).unwrap();
        fs::write(&path, "replacement").unwrap();
        assert_eq!(
            commit(&path, &original, &mut writer, b"original", b"new"),
            Err(drift())
        );
        assert_eq!(fs::read(&path).unwrap(), b"replacement");
        assert_eq!(fs::read(moved.join(name)).unwrap(), b"original");
    }
}
