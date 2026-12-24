// Prompt: prompts/cli/live-local-sandbox.prompt.md

//! Disposable workspace copy and bounded untrusted report collection.
//!
//! Creates a short root under `/tmp/pdd-<short>` (so Unix socket paths stay
//! well under macOS's 103-byte `sun_path` limit), copies only non-ignored,
//! non-secret repository files with symlink-escape prevention, initializes a
//! clean remote-free Git repo with test identity and disabled hooks, and
//! collects bounded regular files from the designated report folder tagged as
//! untrusted data.

use pdd_infra::git::git_exec;
use pdd_infra::redact::redact_secrets;
use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

const MAX_COPY_FILE_BYTES: u64 = 16 * 1024 * 1024;
const MAX_REPORT_FILE_BYTES: u64 = 1024 * 1024;
const MAX_REPORT_TOTAL_BYTES: u64 = 4 * 1024 * 1024;
const MAX_REPORT_FILES: usize = 64;

/// A single bounded regular file returned from the sandbox's `PDD_REPORT_DIR`.
/// Always marked untrusted; never executed or copied back into the real repo.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UntrustedReportArtifact {
    relative_path: String,
    content: String,
    untrusted: bool,
}

impl UntrustedReportArtifact {
    pub fn relative_path(&self) -> &str {
        &self.relative_path
    }

    pub fn content(&self) -> &str {
        &self.content
    }

    pub const fn is_untrusted(&self) -> bool {
        self.untrusted
    }
}

/// Prepared disposable directory layout under `/tmp/pdd-<short>`.
#[derive(Debug)]
pub struct DisposableWorkspace {
    root: PathBuf,
    work_dir: PathBuf,
    home_dir: PathBuf,
    tmp_dir: PathBuf,
    report_dir: PathBuf,
    sock_dir: PathBuf,
    endpoints_file: PathBuf,
}

impl DisposableWorkspace {
    /// Allocate `/tmp/pdd-<short>` (mode `0700`) and populate a sanitized copy of `repo_root`.
    pub fn prepare(repo_root: &Path, run_id: &str) -> Result<Self, String> {
        let short = short_run_tag(run_id);
        let root = short_sandbox_base_dir().join(format!("pdd-{short}"));
        if root.exists() {
            let _ = fs::remove_dir_all(&root);
        }
        create_private_dir(&root)?;
        let work_dir = root.join("w");
        let home_dir = root.join("h");
        let tmp_dir = root.join("t");
        let report_dir = root.join("r");
        let sock_dir = root.join("s");
        let endpoints_file = root.join("e.json");

        for d in [&work_dir, &home_dir, &tmp_dir, &report_dir, &sock_dir] {
            create_private_dir(d)?;
        }
        fs::write(&endpoints_file, "{}\n")
            .map_err(|e| format!("Failed to initialize endpoints file: {e}"))?;

        let canon_repo = fs::canonicalize(repo_root)
            .map_err(|e| format!("Failed to resolve repository root: {e}"))?;
        let ignored = collect_git_ignored_paths(&canon_repo);
        copy_sanitized_tree(&canon_repo, &canon_repo, &work_dir, &ignored)?;
        init_disposable_git_repo(&work_dir);

        Ok(Self {
            root,
            work_dir,
            home_dir,
            tmp_dir,
            report_dir,
            sock_dir,
            endpoints_file,
        })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    pub fn work_dir(&self) -> &Path {
        &self.work_dir
    }

    pub fn home_dir(&self) -> &Path {
        &self.home_dir
    }

    pub fn tmp_dir(&self) -> &Path {
        &self.tmp_dir
    }

    pub fn report_dir(&self) -> &Path {
        &self.report_dir
    }

    pub fn sock_dir(&self) -> &Path {
        &self.sock_dir
    }

    pub fn endpoints_file(&self) -> &Path {
        &self.endpoints_file
    }

    /// Write read-only endpoint mapping JSON for the sandboxed run.
    pub fn write_endpoints_map(&self, endpoints: &BTreeMap<String, String>) -> Result<(), String> {
        let json = serde_json::to_string_pretty(endpoints)
            .map_err(|e| format!("Failed to encode endpoint map: {e}"))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&self.endpoints_file, fs::Permissions::from_mode(0o600));
        }
        fs::write(&self.endpoints_file, format!("{json}\n"))
            .map_err(|e| format!("Failed to write endpoints map: {e}"))?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&self.endpoints_file, fs::Permissions::from_mode(0o444));
        }
        Ok(())
    }

    /// Collect bounded regular files from `report_dir`, rejecting symlinks and path escapes.
    pub fn collect_untrusted_reports(
        &self,
        extra_secrets: &[String],
    ) -> Vec<UntrustedReportArtifact> {
        let mut out = Vec::new();
        let mut total_bytes: u64 = 0;
        let Ok(lmeta) = fs::symlink_metadata(&self.report_dir) else {
            return out;
        };
        if lmeta.file_type().is_symlink() || !lmeta.file_type().is_dir() {
            return out;
        }
        let Ok(canon_root) = fs::canonicalize(&self.root) else {
            return out;
        };
        let Ok(canon_report) = fs::canonicalize(&self.report_dir) else {
            return out;
        };
        if canon_report != canon_root.join("r") {
            return out;
        }
        collect_reports_rec(
            &canon_report,
            &canon_report,
            extra_secrets,
            &mut total_bytes,
            &mut out,
        );
        out
    }

    /// Cleanly delete the disposable workspace root.
    pub fn cleanup(&self) -> Result<(), String> {
        if !self.root.exists() {
            return Ok(());
        }
        make_tree_writable(&self.root);
        fs::remove_dir_all(&self.root).map_err(|e| {
            format!(
                "Failed to clean up disposable sandbox {}: {e}",
                self.root.display()
            )
        })
    }
}

impl Drop for DisposableWorkspace {
    fn drop(&mut self) {
        let _ = self.cleanup();
    }
}

/// Short base directory (`/tmp` on Unix) so `/tmp/pdd-XXXXXX/s/px.sock` stays <= 30 bytes,
/// safely beneath macOS's 103-byte Unix socket path limit.
pub fn short_sandbox_base_dir() -> PathBuf {
    #[cfg(unix)]
    {
        PathBuf::from("/tmp")
    }
    #[cfg(not(unix))]
    {
        std::env::temp_dir()
    }
}

fn short_run_tag(run_id: &str) -> String {
    let clean: String = run_id
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .take(8)
        .collect();
    if clean.is_empty() {
        "run000".to_string()
    } else {
        clean
    }
}

fn create_private_dir(path: &Path) -> Result<(), String> {
    fs::create_dir_all(path)
        .map_err(|e| format!("Failed to create directory {}: {e}", path.display()))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o700));
    }
    Ok(())
}

fn make_tree_writable(dir: &Path) {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if let Ok(meta) = fs::symlink_metadata(dir) {
            if meta.file_type().is_symlink() {
                return;
            }
            if meta.is_dir() {
                let _ = fs::set_permissions(dir, fs::Permissions::from_mode(0o700));
                if let Ok(rd) = fs::read_dir(dir) {
                    for entry in rd.flatten() {
                        make_tree_writable(&entry.path());
                    }
                }
            } else {
                let _ = fs::set_permissions(dir, fs::Permissions::from_mode(0o600));
            }
        }
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
    }
}

fn collect_git_ignored_paths(repo_root: &Path) -> HashSet<String> {
    let mut ignored = HashSet::new();
    let res = git_exec(
        repo_root,
        &[
            "status",
            "--ignored=matching",
            "--porcelain=v1",
            "-z",
            "-uall",
        ],
    );
    if !res.ok() {
        return ignored;
    }
    for entry in res.stdout_utf8().split('\0') {
        if let Some(rest) = entry.strip_prefix("!! ") {
            let trimmed = rest.trim_end_matches('/');
            if !trimmed.is_empty() {
                ignored.insert(trimmed.to_string());
            }
        }
    }
    ignored
}

/// Returns true if a file or directory name is a known secret, environment,
/// credential, VCS metadata, or key path that MUST NEVER enter the disposable copy.
pub fn is_excluded_secret_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        ".git"
            | ".env"
            | ".aws"
            | ".ssh"
            | ".gnupg"
            | ".kube"
            | ".codex"
            | ".claude"
            | ".npmrc"
            | ".netrc"
            | ".pypirc"
            | ".dockercfg"
            | ".docker"
            | "credentials"
            | "credentials.json"
            | "id_rsa"
            | "id_ed25519"
            | "id_ecdsa"
            | "id_dsa"
            | "target"
    ) {
        return true;
    }
    if lower.starts_with(".env.")
        || lower.ends_with(".env")
        || lower.starts_with("id_rsa")
        || lower.starts_with("id_ed25519")
        || lower.starts_with("id_ecdsa")
        || lower.starts_with("id_dsa")
        || lower.starts_with("service-account") && lower.ends_with(".json")
    {
        return true;
    }
    matches!(
        Path::new(&lower).extension().and_then(|e| e.to_str()),
        Some("pem" | "key" | "p12" | "pfx" | "jks" | "keystore" | "kdbx")
    )
}

fn copy_sanitized_tree(
    canon_repo: &Path,
    src_dir: &Path,
    dst_dir: &Path,
    ignored: &HashSet<String>,
) -> Result<(), String> {
    let entries =
        fs::read_dir(src_dir).map_err(|e| format!("Failed to read {}: {e}", src_dir.display()))?;
    for entry in entries.flatten() {
        let file_name = entry.file_name();
        let Some(name_str) = file_name.to_str() else {
            continue;
        };
        if is_excluded_secret_name(name_str) {
            continue;
        }
        let src_path = entry.path();
        let rel = src_path
            .strip_prefix(canon_repo)
            .ok()
            .map(|p| p.to_string_lossy().replace('\\', "/"))
            .unwrap_or_default();
        if !rel.is_empty() && ignored.contains(&rel) {
            continue;
        }
        let Ok(meta) = fs::symlink_metadata(&src_path) else {
            continue;
        };
        let ft = meta.file_type();
        let dst_path = dst_dir.join(&file_name);

        if ft.is_symlink() {
            // Only allow safe in-tree regular-file symlinks that stay inside canon_repo,
            // do not resolve to any git-ignored file or directory, and do not resolve
            // to any excluded secret path.
            let Ok(resolved) = fs::canonicalize(&src_path) else {
                continue;
            };
            if !resolved.starts_with(canon_repo) {
                continue;
            }
            if let Ok(resolved_rel) = resolved.strip_prefix(canon_repo) {
                let mut ancestor = PathBuf::new();
                let mut points_to_ignored = false;
                for comp in resolved_rel.components() {
                    ancestor.push(comp.as_os_str());
                    let key = ancestor.to_string_lossy().replace('\\', "/");
                    if ignored.contains(&key) {
                        points_to_ignored = true;
                        break;
                    }
                }
                if points_to_ignored {
                    continue;
                }
            }
            if resolved
                .components()
                .any(|c| c.as_os_str().to_str().is_some_and(is_excluded_secret_name))
            {
                continue;
            }
            if let Ok(target_meta) = fs::metadata(&resolved) {
                if target_meta.is_file() && target_meta.len() <= MAX_COPY_FILE_BYTES {
                    let _ = fs::copy(&resolved, &dst_path);
                }
            }
            continue;
        }

        if ft.is_dir() {
            fs::create_dir_all(&dst_path)
                .map_err(|e| format!("Failed to create dir {}: {e}", dst_path.display()))?;
            copy_sanitized_tree(canon_repo, &src_path, &dst_path, ignored)?;
        } else if ft.is_file() {
            if meta.len() > MAX_COPY_FILE_BYTES {
                continue;
            }
            fs::copy(&src_path, &dst_path)
                .map_err(|e| format!("Failed to copy {}: {e}", src_path.display()))?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                let mode = meta.permissions().mode() & 0o755;
                let _ = fs::set_permissions(&dst_path, fs::Permissions::from_mode(mode | 0o600));
            }
        }
        // Sockets, FIFOs, block/char devices are silently skipped.
    }
    Ok(())
}

fn init_disposable_git_repo(work_dir: &Path) {
    if !git_exec(work_dir, &["init", "-q"]).ok() {
        return;
    }
    let _ = git_exec(work_dir, &["config", "user.name", "PDD Sandbox"]);
    let _ = git_exec(
        work_dir,
        &["config", "user.email", "pdd-sandbox@local.invalid"],
    );
    let _ = git_exec(work_dir, &["config", "core.hooksPath", "/dev/null"]);
    let _ = git_exec(work_dir, &["add", "-A"]);
    let _ = git_exec(
        work_dir,
        &[
            "commit",
            "-q",
            "--allow-empty",
            "-m",
            "pdd disposable snapshot",
        ],
    );
}

fn collect_reports_rec(
    canon_root: &Path,
    dir: &Path,
    extra_secrets: &[String],
    total_bytes: &mut u64,
    out: &mut Vec<UntrustedReportArtifact>,
) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();

    for path in paths {
        if out.len() >= MAX_REPORT_FILES {
            return;
        }
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            collect_reports_rec(canon_root, &path, extra_secrets, total_bytes, out);
        } else if meta.is_file() {
            let size = meta.len();
            if size > MAX_REPORT_FILE_BYTES || *total_bytes + size > MAX_REPORT_TOTAL_BYTES {
                continue;
            }
            let Ok(canon_file) = fs::canonicalize(&path) else {
                continue;
            };
            if !canon_file.starts_with(canon_root) {
                continue;
            }
            let Ok(bytes) = fs::read(&canon_file) else {
                continue;
            };
            *total_bytes += bytes.len() as u64;
            let rel = canon_file
                .strip_prefix(canon_root)
                .ok()
                .map(|p| p.to_string_lossy().replace('\\', "/"))
                .unwrap_or_default();
            let raw_text = String::from_utf8_lossy(&bytes).into_owned();
            let safe_text = redact_secrets(&raw_text, extra_secrets);
            out.push(UntrustedReportArtifact {
                relative_path: rel,
                content: safe_text,
                untrusted: true,
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn disposable_copy_strips_secrets_and_remotes_and_tags_reports_untrusted() {
        let dir = tempdir().unwrap();
        let repo = dir.path().join("repo");
        fs::create_dir_all(&repo).unwrap();
        assert!(git_exec(&repo, &["init", "-q"]).ok());
        assert!(git_exec(
            &repo,
            &["remote", "add", "origin", "https://example.com/secret.git"]
        )
        .ok());
        fs::write(repo.join("app.txt"), "hello\n").unwrap();
        fs::write(repo.join(".env"), "API_KEY=supersecret\n").unwrap();
        fs::write(repo.join(".env.local"), "SECRET=123\n").unwrap();
        fs::write(repo.join("server.pem"), "PRIVATE KEY\n").unwrap();
        fs::write(repo.join("id_rsa"), "SSH KEY\n").unwrap();
        fs::write(repo.join(".gitignore"), "ignored.log\n").unwrap();
        fs::write(repo.join("ignored.log"), "do not copy\n").unwrap();

        let ws = DisposableWorkspace::prepare(&repo, "a1b2c3d4").unwrap();
        // Socket path fits macOS 103-byte limit easily
        assert!(ws.sock_dir().join("px.sock").to_string_lossy().len() < 80);
        assert!(ws.work_dir().join("app.txt").is_file());
        assert!(!ws.work_dir().join(".env").exists());
        assert!(!ws.work_dir().join(".env.local").exists());
        assert!(!ws.work_dir().join("server.pem").exists());
        assert!(!ws.work_dir().join("id_rsa").exists());
        assert!(!ws.work_dir().join("ignored.log").exists());

        // Remotes stripped and sandbox test git identity configured
        let remotes = git_exec(ws.work_dir(), &["remote"]).stdout_utf8();
        assert!(remotes.trim().is_empty(), "remotes={remotes}");
        let name = git_exec(ws.work_dir(), &["config", "user.name"]).stdout_utf8();
        assert_eq!(name.trim(), "PDD Sandbox");

        // Reports returned as untrusted data only
        fs::write(ws.report_dir().join("out.txt"), "result ok").unwrap();
        let reports = ws.collect_untrusted_reports(&[]);
        assert_eq!(reports.len(), 1);
        assert!(reports[0].is_untrusted());
        assert_eq!(reports[0].relative_path(), "out.txt");
        assert_eq!(reports[0].content(), "result ok");
    }
}
