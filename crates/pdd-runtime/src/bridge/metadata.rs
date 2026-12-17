// Prompt: prompts/cli/runtime-seam.prompt.md

//! Privacy-respecting repository metadata normalization for hosted runtime headers
//! (`X-PDD-Repo-Slug` and opaque SHA-256 `X-PDD-Project-Id`).

use crate::client::auth::sha256_hex;
use pdd_infra::git::{git_context, git_exec};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use url::Url;

const MAX_SEGMENT_LEN: usize = 100;
const MAX_SLUG_LEN: usize = 256;
const MAX_SUBGROUP_SEGMENTS: usize = 6;

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RepoMetadataHeaders {
    pub opt_out: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub repo_slug: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub project_id: Option<String>,
}

/// True when repo metadata headers are disabled via CLI flag, `PDD_NO_REPO_METADATA`,
/// or `PDD_TELEMETRY`.
pub fn repo_metadata_opted_out(env: &BTreeMap<String, String>, cli_opt_out: bool) -> bool {
    if cli_opt_out {
        return true;
    }
    if env.get("PDD_NO_REPO_METADATA").is_some_and(|v| {
        matches!(
            v.trim().to_ascii_lowercase().as_str(),
            "1" | "true" | "yes" | "on"
        )
    }) {
        return true;
    }
    env.get("PDD_TELEMETRY").is_some_and(|v| {
        matches!(
            v.trim().to_ascii_lowercase().as_str(),
            "0" | "false" | "off" | "no"
        )
    })
}

fn is_safe_segment(seg: &str) -> bool {
    !seg.is_empty()
        && seg.len() <= MAX_SEGMENT_LEN
        && seg != "."
        && seg != ".."
        && seg
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
}

fn is_valid_scp_host(host: &str, had_user: bool) -> bool {
    if host.is_empty()
        || host.starts_with('.')
        || host.ends_with('.')
        || host.starts_with('-')
        || host.ends_with('-')
    {
        return false;
    }
    if !host
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_' | b'[' | b']'))
    {
        return false;
    }
    had_user || host.contains('.')
}

/// Parse a Git remote URL into `(lowercase_host, normalized_slug)`.
/// Strictly rejects local paths, `file://`, Windows paths, relative paths, and home paths.
fn normalize_remote(raw: &str) -> Option<(String, String)> {
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || trimmed.bytes().any(|b| b < 0x20 || b == 0x7f)
        || trimmed.contains('\\')
        || trimmed.starts_with('/')
        || trimmed.starts_with("./")
        || trimmed.starts_with("../")
        || trimmed.starts_with('~')
    {
        return None;
    }

    let (host, raw_path) = if trimmed.contains("://") {
        let parsed = Url::parse(trimmed).ok()?;
        if !matches!(
            parsed.scheme(),
            "https" | "http" | "ssh" | "git" | "git+ssh" | "git+https"
        ) {
            return None;
        }
        let host = parsed.host_str()?.trim().to_ascii_lowercase();
        if host.is_empty() {
            return None;
        }
        (host, parsed.path().to_string())
    } else {
        let (host_part, path_part) = trimmed.split_once(':')?;
        if host_part.is_empty() || host_part.contains('/') {
            return None;
        }
        // Reject Windows drive-letter paths such as `C:/repo` or `C:repo`.
        if host_part.len() == 1 && host_part.as_bytes()[0].is_ascii_alphabetic() {
            return None;
        }
        let (had_user, host_raw) = match host_part.rsplit_once('@') {
            Some((user, host)) if !user.is_empty() => (true, host),
            Some(_) => return None,
            None => (false, host_part),
        };
        if !is_valid_scp_host(host_raw, had_user) {
            return None;
        }
        let clean_path = path_part.split(['?', '#']).next().unwrap_or("");
        (host_raw.to_ascii_lowercase(), clean_path.to_string())
    };

    let trimmed_path = raw_path.trim_matches('/');
    let without_git = trimmed_path
        .strip_suffix(".git")
        .unwrap_or(trimmed_path)
        .trim_end_matches('/');
    if without_git.is_empty() {
        return None;
    }

    let segments: Vec<&str> = without_git.split('/').collect();
    let allowed_depth = if matches!(host.as_str(), "github.com" | "bitbucket.org") {
        segments.len() == 2
    } else {
        (2..=MAX_SUBGROUP_SEGMENTS).contains(&segments.len()) && !segments.contains(&"-")
    };
    if !allowed_depth || !segments.iter().all(|seg| is_safe_segment(seg)) {
        return None;
    }

    let slug = segments.join("/");
    if slug.len() > MAX_SLUG_LEN {
        return None;
    }
    Some((host, slug))
}

/// Normalize a Git remote URL to `owner/repo` (or subgroup path for non-GitHub hosts).
/// Returns `None` for local paths, `file://`, home paths, or malformed inputs.
pub fn normalize_remote_to_repo_slug(raw: &str) -> Option<String> {
    normalize_remote(raw).map(|(_, slug)| slug)
}

fn opaque_project_id(seed: &str) -> String {
    format!("sha256:{}", sha256_hex(seed.as_bytes()))
}

/// Resolve `X-PDD-Repo-Slug` and opaque SHA-256 `X-PDD-Project-Id` for hosted requests.
pub fn resolve_repo_metadata(
    cwd: &Path,
    env: &BTreeMap<String, String>,
    cli_opt_out: bool,
) -> RepoMetadataHeaders {
    if repo_metadata_opted_out(env, cli_opt_out) {
        return RepoMetadataHeaders {
            opt_out: true,
            repo_slug: None,
            project_id: None,
        };
    }

    let remote_out = git_exec(
        cwd,
        &[
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "core.fsmonitor=false",
            "remote",
            "get-url",
            "origin",
        ],
    );
    if remote_out.ok() {
        if let Some((host, slug)) = normalize_remote(&remote_out.stdout_utf8()) {
            let pid = opaque_project_id(&format!(
                "pdd-project:remote:{host}/{}",
                slug.to_ascii_lowercase()
            ));
            return RepoMetadataHeaders {
                opt_out: false,
                repo_slug: Some(slug),
                project_id: Some(pid),
            };
        }
    }

    let project_id = if let Some(ctx) = git_context(cwd) {
        opaque_project_id(&format!(
            "pdd-project:git-common-dir:{}",
            ctx.common_dir.to_string_lossy()
        ))
    } else {
        let canon = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
        opaque_project_id(&format!("pdd-project:dir:{}", canon.to_string_lossy()))
    };
    RepoMetadataHeaders {
        opt_out: false,
        repo_slug: None,
        project_id: Some(project_id),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    fn git_ok(dir: &Path, args: &[&str]) {
        let status = Command::new("git")
            .args(args)
            .current_dir(dir)
            .status()
            .expect("spawn git");
        assert!(status.success(), "git {args:?} failed");
    }

    #[test]
    fn normalizes_https_ssh_and_subgroup_remotes_stripping_secrets() {
        assert_eq!(
            normalize_remote_to_repo_slug("https://github.com/owner/repo.git").as_deref(),
            Some("owner/repo")
        );
        assert_eq!(
            normalize_remote_to_repo_slug(
                "https://user:secret@github.com:443/owner/repo.git?token=abc#frag"
            )
            .as_deref(),
            Some("owner/repo")
        );
        assert_eq!(
            normalize_remote_to_repo_slug("git@github.com:owner/repo.git").as_deref(),
            Some("owner/repo")
        );
        assert_eq!(
            normalize_remote_to_repo_slug("ssh://git@github.com:22/owner/repo.git").as_deref(),
            Some("owner/repo")
        );
        assert_eq!(
            normalize_remote_to_repo_slug("git+ssh://git@github.com/owner/repo").as_deref(),
            Some("owner/repo")
        );
        assert_eq!(
            normalize_remote_to_repo_slug("https://gitlab.com/org/sub/repo.git").as_deref(),
            Some("org/sub/repo")
        );
        assert_eq!(
            normalize_remote_to_repo_slug("git@gitlab.com:org/sub/repo.git").as_deref(),
            Some("org/sub/repo")
        );
    }

    #[test]
    fn rejects_local_paths_file_urls_windows_paths_and_web_subpaths() {
        for bad in [
            "",
            "   ",
            "/home/alice/repo",
            "/tmp/some-local-path",
            "../foo/bar",
            "./foo/bar",
            "~/repos/app",
            "C:\\Users\\alice\\repo",
            "C:/Users/alice/repo",
            "file:///home/alice/repo.git",
            "https://github.com/owner/repo/tree/main",
            "https://gitlab.com/org/repo/-/issues/1",
            "https://github.com/owner/repo\r\nX-Injected: 1",
            "not-a-remote",
        ] {
            assert_eq!(
                normalize_remote_to_repo_slug(bad),
                None,
                "should reject {bad:?}"
            );
        }
    }

    #[test]
    fn opt_out_honors_flag_and_env_vars() {
        let empty = BTreeMap::new();
        assert!(!repo_metadata_opted_out(&empty, false));
        assert!(repo_metadata_opted_out(&empty, true));

        for val in ["1", "true", "TRUE", "yes", "on"] {
            let env = BTreeMap::from([("PDD_NO_REPO_METADATA".to_string(), val.to_string())]);
            assert!(
                repo_metadata_opted_out(&env, false),
                "PDD_NO_REPO_METADATA={val}"
            );
        }
        for val in ["0", "false", "FALSE", "off", "no"] {
            let env = BTreeMap::from([("PDD_TELEMETRY".to_string(), val.to_string())]);
            assert!(repo_metadata_opted_out(&env, false), "PDD_TELEMETRY={val}");
        }
        let enabled = BTreeMap::from([
            ("PDD_NO_REPO_METADATA".to_string(), "0".to_string()),
            ("PDD_TELEMETRY".to_string(), "1".to_string()),
        ]);
        assert!(!repo_metadata_opted_out(&enabled, false));
    }

    #[test]
    fn resolve_shares_project_id_across_remote_forms_and_linked_worktrees() {
        let tmp = tempfile::tempdir().unwrap();
        let repo = tmp.path().join("repo");
        fs::create_dir_all(&repo).unwrap();
        git_ok(&repo, &["init", "-q"]);
        git_ok(&repo, &["config", "user.email", "test@example.com"]);
        git_ok(&repo, &["config", "user.name", "Test"]);
        fs::write(repo.join("README.md"), "hi\n").unwrap();
        git_ok(&repo, &["add", "README.md"]);
        git_ok(&repo, &["commit", "-q", "-m", "init"]);

        let empty = BTreeMap::new();
        // Local-only repo: no repo_slug, opaque sha256 project_id shared by linked worktree.
        let wt = tmp.path().join("wt-linked");
        git_ok(
            &repo,
            &[
                "worktree",
                "add",
                "-q",
                "-b",
                "branch-a",
                wt.to_str().unwrap(),
            ],
        );
        let main_meta = resolve_repo_metadata(&repo, &empty, false);
        let wt_meta = resolve_repo_metadata(&wt, &empty, false);
        assert_eq!(main_meta.repo_slug, None);
        assert_eq!(wt_meta.repo_slug, None);
        assert_eq!(main_meta.project_id, wt_meta.project_id);
        let pid = main_meta.project_id.as_deref().unwrap();
        assert!(
            pid.starts_with("sha256:") && pid.len() == 71,
            "opaque digest: {pid}"
        );
        assert!(!pid.contains("repo") && !pid.contains('/'));

        // HTTPS with creds and SSH produce identical slug and project_id.
        git_ok(
            &repo,
            &[
                "remote",
                "add",
                "origin",
                "https://user:secret@github.com:443/example-org/demo-app.git?token=abc#frag",
            ],
        );
        let https_meta = resolve_repo_metadata(&repo, &empty, false);
        git_ok(
            &repo,
            &[
                "remote",
                "set-url",
                "origin",
                "git@github.com:example-org/demo-app.git",
            ],
        );
        let ssh_meta = resolve_repo_metadata(&repo, &empty, false);
        assert_eq!(
            https_meta.repo_slug.as_deref(),
            Some("example-org/demo-app")
        );
        assert_eq!(https_meta, ssh_meta);

        // Opt-out suppresses both headers completely.
        let opted_out = resolve_repo_metadata(&repo, &empty, true);
        assert!(opted_out.opt_out);
        assert_eq!(opted_out.repo_slug, None);
        assert_eq!(opted_out.project_id, None);
    }
}
