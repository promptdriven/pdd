use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;

pub(crate) fn write_executable(path: &Path, bytes: impl AsRef<[u8]>, mode: u32) {
    let parent = path.parent().unwrap();
    fs::create_dir_all(parent).unwrap();
    let stage = tempfile::tempdir_in(parent).unwrap();
    let source = stage.path().join("source");
    let executable = stage.path().join("executable");
    fs::write(&source, bytes).unwrap();

    // A sibling fork can inherit writable descriptors even across a rename.
    // Only the copy process opens the executable inode for writing.
    let status = Command::new("cp")
        .arg(&source)
        .arg(&executable)
        .status()
        .expect("start executable fixture copy");
    assert!(
        status.success(),
        "copy fixture for {}: {status}",
        path.display()
    );
    fs::set_permissions(&executable, fs::Permissions::from_mode(mode)).unwrap();
    fs::rename(executable, path).unwrap();
}
