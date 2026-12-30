// Prompt: prompts/cli/cli-update.prompt.md

use super::kind::{InstallClassification, PathOwnerUidFn};
use crate::release::{is_newer_release, parse_release_version};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Seek, Write};
use std::path::Path;

pub(super) fn owned(path: &Path) -> bool {
    owned_with_uid(path, None, None)
}

fn owned_with_uid(
    path: &Path,
    uid_override: Option<Option<u32>>,
    owner_uid_override: Option<PathOwnerUidFn<'_>>,
) -> bool {
    #[cfg(not(unix))]
    let _ = (uid_override, owner_uid_override);
    let Ok(meta) = fs::symlink_metadata(path) else {
        return false;
    };
    if !(meta.is_file() || meta.is_dir()) || meta.permissions().readonly() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let uid = uid_override.unwrap_or_else(|| Some(pdd_infra::fs_safe::current_uid()));
        let owner = owner_uid_override.map_or_else(|| meta.uid(), |lookup| lookup(path, &meta));
        let forbidden = if meta.is_dir() { 0o4002 } else { 0o6002 };
        uid.is_none_or(|uid| uid != 0 && owner == uid)
            && meta.mode() & 0o200 != 0
            && meta.mode() & forbidden == 0
            && (!meta.is_dir() || meta.mode() & 0o100 != 0)
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
        use windows_sys::Win32::Storage::FileSystem::{
            FILE_ATTRIBUTE_REPARSE_POINT, FILE_FLAG_BACKUP_SEMANTICS, FILE_FLAG_OPEN_REPARSE_POINT,
        };
        if meta.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
            return false;
        }
        File::options()
            .read(true)
            .custom_flags(FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT)
            .open(path)
            .is_ok_and(|file| {
                crate::project::global_instruction_owned_by_user(&file, &meta).unwrap_or(false)
            })
    }
    #[cfg(not(any(unix, windows)))]
    {
        false
    }
}

/// RAII wrapper around `.pdd-update.lock` that explicitly releases the OS advisory lock
/// before closing the descriptor so a sibling Unix `fork()` between `fork` and `execve`
/// cannot transiently hold the open file description locked past drop.
pub(super) struct UpdateLock(File);

impl std::ops::Deref for UpdateLock {
    type Target = File;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl Drop for UpdateLock {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

// Outside the replaceable tree, so a directory exchange never releases the lock.
// Manual updates take the same lock but ignore the automatic attempt timestamp.
pub(super) fn claim(
    install: &InstallClassification,
    native: Option<&Path>,
    uid_override: Option<Option<u32>>,
    owner_uid_override: Option<PathOwnerUidFn<'_>>,
) -> Option<UpdateLock> {
    let owned = |path: &Path| owned_with_uid(path, uid_override, owner_uid_override);
    let dir = if let Some(bin) = native {
        let real = bin.canonicalize().ok()?;
        if !owned(&real) {
            return None;
        }
        real.parent()?.to_owned()
    } else {
        let prefix = install.prefix.as_ref()?;
        if !owned(prefix) || !owned(install.real_package_root.as_ref()?) {
            return None;
        }
        if install.python_upgrade().is_some() {
            prefix.parent()?.to_owned()
        } else {
            prefix.clone()
        }
    };
    if !owned(&dir) {
        return None;
    }
    let path = dir.join(".pdd-update.lock");
    let mut options = OpenOptions::new();
    options.create(true).read(true).write(true);
    #[cfg(unix)]
    {
        use rustix::fs::OFlags;
        use std::os::unix::fs::OpenOptionsExt;
        options
            .mode(0o600)
            .custom_flags((OFlags::NOFOLLOW | OFlags::NONBLOCK).bits() as i32);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        options.custom_flags(windows_sys::Win32::Storage::FileSystem::FILE_FLAG_OPEN_REPARSE_POINT);
    }
    let file = options.open(&path).ok()?;
    file.try_lock().ok()?;
    let lock = UpdateLock(file);
    if !owned(&path) || !lock.metadata().ok()?.is_file() {
        return None;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if lock.metadata().ok()?.nlink() != 1 {
            return None;
        }
    }
    Some(lock)
}

pub(super) fn record_attempt(mut lock: &File, now: i64) -> Option<()> {
    let mut raw = String::new();
    lock.rewind().ok()?;
    (&mut lock).take(32).read_to_string(&mut raw).ok()?;
    if !raw.is_empty() && (0..86400).contains(&now.checked_sub(raw.parse::<i64>().ok()?)?) {
        return None;
    }
    lock.rewind().ok()?;
    let stamp = now.to_string();
    lock.write_all(stamp.as_bytes()).ok()?;
    lock.set_len(stamp.len() as u64).ok()?;
    lock.sync_data().ok()
}

pub(super) fn newer(version: &str, current: &str) -> bool {
    let core = if let Some((core, build)) = version.split_once('+') {
        if build.split('.').any(|part| {
            part.is_empty() || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
        }) {
            return false;
        }
        core
    } else {
        version
    };
    parse_release_version(core).as_deref() == Some(core) && is_newer_release(core, current)
}

pub(super) fn version_matches(path: &Path, version: &str) -> bool {
    let Ok(home) = tempfile::tempdir() else {
        return false;
    };
    let mut cmd = std::process::Command::new(path);
    cmd.arg("--version")
        .env_clear()
        .env("HOME", home.path())
        .env("PDD_PACKAGE_ROOT", home.path())
        .env("PDD_PATH_PROBE", "1")
        .env("PDD_NO_UPDATE_CHECK", "1")
        .current_dir(home.path());
    let reply = pdd_infra::subprocess::run_prepared_command(cmd, None, 5000);
    reply.ok() && reply.stdout().trim() == version
}
