use pdd_infra::fs_safe::{read_regular_bytes, ReadStatus};
use pdd_infra::git::{
    git_exec, git_files, list_project_files, resolve_project_root, ProjectKind, ProjectRoot,
};
use pdd_infra::path::is_secret_path;
use serde_json::Value;
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

pub const WORKSPACE_CONTROL_FILE: &str = "pdd-workspace.json";
const MAX_POLICY_BYTES: usize = 10_485_760;

#[derive(Debug, Clone)]
pub struct WorkspaceError {
    code: String,
    message: String,
    exit_code: i32,
}

impl WorkspaceError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        let code_s = code.into();
        let msg_s = message.into();
        Self {
            message: format!("{code_s}: {msg_s}"),
            code: code_s,
            exit_code: 4,
        }
    }

    pub fn code(&self) -> &str {
        &self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn exit_code(&self) -> i32 {
        self.exit_code
    }
}

#[derive(Debug, Clone, Default)]
pub struct WorkspacePolicy {
    configured: bool,
    allowed_paths: Vec<String>,
}

impl WorkspacePolicy {
    pub fn unconfigured() -> Self {
        Self {
            configured: false,
            allowed_paths: Vec::new(),
        }
    }

    pub fn from_allowed(allowed_paths: Vec<String>) -> Self {
        let dedup: BTreeSet<String> = allowed_paths.into_iter().collect();
        Self {
            configured: true,
            allowed_paths: dedup.into_iter().collect(),
        }
    }

    pub fn is_configured(&self) -> bool {
        self.configured
    }

    pub fn allowed_paths(&self) -> &[String] {
        &self.allowed_paths
    }

    pub fn allows(&self, path: &str) -> bool {
        if !self.configured {
            return true;
        }
        self.allowed_paths.iter().any(|allowed| {
            if allowed.ends_with('/') {
                path.starts_with(allowed.as_str()) && path.len() > allowed.len()
            } else {
                path == allowed
            }
        })
    }

    pub fn require_path(
        &self,
        path: &str,
        from: &str,
        chain: &[String],
        role: &str,
    ) -> Result<(), WorkspaceError> {
        if self.allows(path) {
            return Ok(());
        }
        let mut parts: Vec<&str> = chain
            .iter()
            .map(String::as_str)
            .filter(|s| !s.is_empty())
            .collect();
        if !from.is_empty() {
            parts.push(from);
        }
        if !path.is_empty() {
            parts.push(path);
        }
        Err(WorkspaceError::new(
            "workspace-path-outside",
            format!(
                "{}: required {} is outside {}. Correct or move the reference, or deliberately change allowed_paths.",
                parts.join(" -> "),
                role,
                WORKSPACE_CONTROL_FILE
            ),
        ))
    }
}

pub fn is_valid_allowed_path(value: &str) -> bool {
    if value.is_empty() || value.starts_with('~') || value.starts_with('/') {
        return false;
    }
    if value.bytes().any(|b| {
        b <= 0x1f
            || b == 0x7f
            || matches!(
                b,
                b'\\' | b'*' | b'?' | b'[' | b']' | b'{' | b'}' | b':' | b'$' | b'%'
            )
    }) {
        return false;
    }
    let trimmed = value.strip_suffix('/').unwrap_or(value);
    !trimmed
        .split('/')
        .any(|p| p.is_empty() || p == "." || p == ".." || p.eq_ignore_ascii_case(".git"))
}

fn policy_fail(code: &str, reason: &str) -> WorkspaceError {
    WorkspaceError::new(
        code,
        format!(
            "{WORKSPACE_CONTROL_FILE}: {reason}. Correct this regular local policy file and retry."
        ),
    )
}

pub fn load_workspace_policy(root: &Path) -> Result<WorkspacePolicy, WorkspaceError> {
    let project = resolve_project_root(root);
    load_workspace_policy_resolved(root, &project, None)
}

/// Load `pdd-workspace.json` for an already-resolved project root. When
/// `visible_files` is supplied (discovery already listed the tree), reuse it for
/// the policy-file visibility check instead of walking or asking Git again.
fn load_workspace_policy_resolved(
    root: &Path,
    project: &ProjectRoot,
    visible_files: Option<&[String]>,
) -> Result<WorkspacePolicy, WorkspaceError> {
    let canonical_root = fs::canonicalize(root).unwrap_or_else(|_| root.to_path_buf());
    let control_full = canonical_root.join(WORKSPACE_CONTROL_FILE);
    match fs::symlink_metadata(&control_full) {
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            return Ok(WorkspacePolicy::unconfigured());
        }
        Err(_) => {
            return Err(policy_fail(
                "workspace-config-unsafe",
                "cannot safely read policy",
            ))
        }
        Ok(meta) => {
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return Err(policy_fail(
                    "workspace-config-unsafe",
                    "unsafe or oversized policy",
                ));
            }
            if meta.len() as usize > MAX_POLICY_BYTES {
                return Err(policy_fail(
                    "workspace-config-unsafe",
                    "unsafe or oversized policy",
                ));
            }
        }
    }

    let visible = match visible_files {
        Some(files) => files.iter().any(|p| p == WORKSPACE_CONTROL_FILE),
        None => match project.kind() {
            ProjectKind::Git => {
                let git = git_exec(
                    &canonical_root,
                    &[
                        "ls-files",
                        "-z",
                        "-co",
                        "--exclude-standard",
                        "--",
                        WORKSPACE_CONTROL_FILE,
                    ],
                );
                git.ok()
                    && git
                        .stdout_utf8()
                        .split('\0')
                        .any(|p| p == WORKSPACE_CONTROL_FILE)
            }
            // Outside Git there is no index to ask. Require the same property the Git check
            // proves: the policy file is part of the project's visible file list (so an ignored
            // or hidden policy file cannot silently apply).
            ProjectKind::Directory => list_project_files(project)
                .is_ok_and(|files| files.iter().any(|p| p == WORKSPACE_CONTROL_FILE)),
        },
    };
    if !visible {
        return Err(policy_fail(
            "workspace-config-unsafe",
            "cannot safely read policy",
        ));
    }

    let bytes = match read_regular_bytes(
        &canonical_root,
        WORKSPACE_CONTROL_FILE,
        MAX_POLICY_BYTES,
        false,
    ) {
        ReadStatus::Ok(b) => b,
        ReadStatus::Missing => return Ok(WorkspacePolicy::unconfigured()),
        ReadStatus::TooLarge | ReadStatus::Symlink | ReadStatus::NonFile => {
            return Err(policy_fail(
                "workspace-config-unsafe",
                "unsafe or oversized policy",
            ));
        }
        ReadStatus::IoError(_) => {
            return Err(policy_fail(
                "workspace-config-unsafe",
                "cannot safely read policy",
            ));
        }
    };
    let text = String::from_utf8(bytes)
        .map_err(|_| policy_fail("workspace-config-unsafe", "cannot safely read policy"))?;
    parse_workspace_policy_json(&text)
}

pub fn parse_workspace_policy_json(text: &str) -> Result<WorkspacePolicy, WorkspaceError> {
    let doc: Value = serde_json::from_str(text)
        .map_err(|_| policy_fail("workspace-config-invalid", "expected valid JSON"))?;
    let Some(obj) = doc.as_object() else {
        return Err(policy_fail(
            "workspace-config-invalid",
            "expected only allowed_paths with safe repository-relative files or directory/ entries",
        ));
    };
    if obj.len() != 1 {
        return Err(policy_fail(
            "workspace-config-invalid",
            "expected only allowed_paths with safe repository-relative files or directory/ entries",
        ));
    }
    let Some(arr) = obj.get("allowed_paths").and_then(Value::as_array) else {
        return Err(policy_fail(
            "workspace-config-invalid",
            "expected only allowed_paths with safe repository-relative files or directory/ entries",
        ));
    };
    let mut allowed = Vec::with_capacity(arr.len());
    for item in arr {
        let Some(s) = item.as_str() else {
            return Err(policy_fail(
                "workspace-config-invalid",
                "expected only allowed_paths with safe repository-relative files or directory/ entries",
            ));
        };
        if !is_valid_allowed_path(s) {
            return Err(policy_fail(
                "workspace-config-invalid",
                "expected only allowed_paths with safe repository-relative files or directory/ entries",
            ));
        }
        allowed.push(s.to_string());
    }
    Ok(WorkspacePolicy::from_allowed(allowed))
}

/// Identify nested fixture projects under `test/fixtures/<project>/...` that contain
/// both `user_stories/` and `tests/` directories (matching `fixtureProjectRoots` in
/// `@promptdriven/runtime-client@1.1.4`), checking ancestor directories safely without
/// following symlinks.
pub fn fixture_project_roots(root: &Path, files: &[String]) -> Vec<String> {
    let mut directories: std::collections::BTreeMap<String, std::collections::HashSet<&str>> =
        std::collections::BTreeMap::new();
    for path in files {
        let parts: Vec<&str> = path.split('/').collect();
        if parts.len() < 5 || parts[0] != "test" || parts[1] != "fixtures" {
            continue;
        }
        let mut safe = true;
        let mut cur = root.to_path_buf();
        for &part in &parts[..parts.len() - 1] {
            cur.push(part);
            match fs::symlink_metadata(&cur) {
                Ok(meta) if meta.file_type().is_dir() => {}
                _ => {
                    safe = false;
                    break;
                }
            }
        }
        if !safe {
            continue;
        }
        cur.push(parts[parts.len() - 1]);
        let Ok(leaf) = fs::symlink_metadata(&cur) else {
            continue;
        };
        if !leaf.file_type().is_file() && !leaf.file_type().is_symlink() {
            continue;
        }
        for i in 3..parts.len() - 1 {
            let seg = parts[i];
            if seg != "user_stories" && seg != "tests" {
                continue;
            }
            let project = parts[..i].join("/");
            directories.entry(project).or_default().insert(seg);
        }
    }
    directories
        .into_iter()
        .filter(|(_, dirs)| dirs.contains("user_stories") && dirs.contains("tests"))
        .map(|(project, _)| project)
        .collect()
}

/// List discovery files keeping every path relative to `root`, the base that
/// readers join them to. `git ls-files` run in a subdirectory is already scoped
/// to that subdirectory, so it must not be widened to the worktree top level.
fn list_discovery_files(project: &ProjectRoot, root: &Path) -> Result<Vec<String>, WorkspaceError> {
    match project.kind() {
        ProjectKind::Git => {
            git_files(root).map_err(|detail| WorkspaceError::new("git-files-unavailable", detail))
        }
        ProjectKind::Directory => list_project_files(project)
            .map_err(|err| WorkspaceError::new(err.code(), err.to_string())),
    }
}

pub type DiscoveryVisibleFiles = (Vec<String>, Vec<String>, Vec<String>, WorkspacePolicy);

pub fn discovery_visible_files_with_excluded(
    root: &Path,
    explicit_files: Option<&[String]>,
    exclude_fixture_projects: bool,
) -> Result<DiscoveryVisibleFiles, WorkspaceError> {
    // Resolve once so policy loading and listing share one Git lookup.
    let project = resolve_project_root(root);
    let all_visible = match explicit_files {
        Some(list) => list.to_vec(),
        None => list_discovery_files(&project, root)?,
    };
    let policy = load_workspace_policy_resolved(
        root,
        &project,
        explicit_files.is_none().then_some(all_visible.as_slice()),
    )?;
    let visible: Vec<String> = all_visible
        .into_iter()
        .filter(|p| !is_secret_path(p))
        .collect();
    let excluded = if exclude_fixture_projects {
        fixture_project_roots(root, &visible)
    } else {
        Vec::new()
    };
    let discovery_visible: Vec<String> = visible
        .iter()
        .filter(|p| policy.allows(p))
        .filter(|p| {
            !excluded.iter().any(|proj| {
                p.starts_with(proj.as_str()) && p.as_bytes().get(proj.len()) == Some(&b'/')
            })
        })
        .cloned()
        .collect();
    Ok((visible, discovery_visible, excluded, policy))
}

pub fn discovery_visible_files(
    root: &Path,
    explicit_files: Option<&[String]>,
    exclude_fixture_projects: bool,
) -> Result<(Vec<String>, Vec<String>, WorkspacePolicy), WorkspaceError> {
    let (visible, discovery_visible, _excluded, policy) =
        discovery_visible_files_with_excluded(root, explicit_files, exclude_fixture_projects)?;
    Ok((visible, discovery_visible, policy))
}
