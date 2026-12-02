use pdd_infra::fs_safe::read_json_object_quiet;
use pdd_infra::fs_safe::{open_options_mode, set_unix_mode};
use pdd_infra::git::git_root;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

const START: &str = "<!-- pdd:start -->";
const END: &str = "<!-- pdd:end -->";

pub const PDD_BLOCK: &str = "<!-- pdd:start -->\nThis project uses PDD — edit the owning `.prompt.md` before changing owned code, and verify with `pdd status`, `pdd lint`, `pdd test`, and `pdd prove`.\nUse `/pdd` in Claude Code, Antigravity, or Gemini, or `$pdd` in Codex (first time? `npm i -g @promptdriven/pdd && pdd setup`).\n<!-- pdd:end -->";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectStack {
    pub language: Option<String>,
    pub test_command: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SetupProjectOutcome {
    pub file: PathBuf,
    pub files: Vec<PathBuf>,
    pub updated_files: Vec<PathBuf>,
    pub changed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InitProjectOutcome {
    pub root: PathBuf,
    pub in_git: bool,
    pub file: PathBuf,
    pub files: Vec<PathBuf>,
    pub updated_files: Vec<PathBuf>,
    pub changed: bool,
    pub language: Option<String>,
    pub test_command: Option<String>,
}

pub fn detect_project_stack(root: &Path) -> ProjectStack {
    if root.as_os_str().is_empty() {
        return ProjectStack {
            language: None,
            test_command: None,
        };
    }
    let has = |name: &str| root.join(name).exists();

    if has("package.json") {
        let pkg = read_json_object_quiet(&root.join("package.json"));
        let raw_test = pkg
            .as_ref()
            .and_then(|o| o.get("scripts"))
            .and_then(|s| s.as_object())
            .and_then(|s| s.get("test"))
            .and_then(|v| v.as_str())
            .map(str::trim)
            .unwrap_or("");
        let has_real_test =
            !raw_test.is_empty() && !raw_test.to_ascii_lowercase().contains("no test specified");
        let pm = if has("pnpm-lock.yaml") {
            "pnpm"
        } else if has("yarn.lock") {
            "yarn"
        } else if has("bun.lock") || has("bun.lockb") {
            "bun"
        } else {
            "npm"
        };
        let language = if has("tsconfig.json") {
            "typescript"
        } else {
            "javascript"
        };
        return ProjectStack {
            language: Some(language.to_string()),
            test_command: has_real_test.then(|| format!("{pm} test")),
        };
    }

    if has("pyproject.toml") || has("pytest.ini") || has("setup.py") {
        let cmd = if has("uv.lock") {
            "uv run pytest"
        } else {
            "pytest"
        };
        return ProjectStack {
            language: Some("python".to_string()),
            test_command: Some(cmd.to_string()),
        };
    }
    if has("go.mod") {
        return ProjectStack {
            language: Some("go".to_string()),
            test_command: Some("go test ./...".to_string()),
        };
    }
    if has("Cargo.toml") {
        return ProjectStack {
            language: Some("rust".to_string()),
            test_command: Some("cargo test".to_string()),
        };
    }
    if has("Gemfile") {
        let cmd = if has(".rspec") {
            "bundle exec rspec"
        } else {
            "bundle exec rake test"
        };
        return ProjectStack {
            language: Some("ruby".to_string()),
            test_command: Some(cmd.to_string()),
        };
    }
    if has("pom.xml") {
        return ProjectStack {
            language: Some("java".to_string()),
            test_command: Some("mvn test".to_string()),
        };
    }
    if has("build.gradle") || has("build.gradle.kts") {
        let cmd = if has("gradlew") {
            "./gradlew test"
        } else {
            "gradle test"
        };
        return ProjectStack {
            language: Some("java".to_string()),
            test_command: Some(cmd.to_string()),
        };
    }
    ProjectStack {
        language: None,
        test_command: None,
    }
}

fn resolve_writable_target(
    file: &Path,
    root: &Path,
) -> Result<(PathBuf, Option<fs::Metadata>), String> {
    let st = match fs::symlink_metadata(file) {
        Ok(m) => m,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            return Ok((file.to_path_buf(), None));
        }
        Err(err) => return Err(format!("{}: {err}", file.display())),
    };
    if st.file_type().is_symlink() {
        let in_repo = (|| -> Option<(PathBuf, fs::Metadata)> {
            let real_root = fs::canonicalize(root).ok()?;
            let resolved = fs::canonicalize(file).ok()?;
            let target_stat = fs::metadata(&resolved).ok()?;
            if !target_stat.is_file() {
                return None;
            }
            let rel = resolved.strip_prefix(&real_root).ok()?;
            if rel.as_os_str().is_empty() {
                return None;
            }
            Some((resolved, target_stat))
        })();
        if let Some((target, target_stat)) = in_repo {
            return Ok((target, Some(target_stat)));
        }
        return Err(format!(
            "{}: cannot write PDD block because the target is a symbolic link pointing outside the repository (or broken).\n  Invariant: pdd init only updates regular CLAUDE.md / AGENTS.md files inside the repository.\n  Fix: Replace \"{}\" with a regular file (or in-repo symlink) or add the 4-line PDD block manually.\n  Rerun: pdd init",
            file.display(),
            file.display()
        ));
    }
    if !st.is_file() {
        return Err(format!(
            "{}: cannot write PDD block because the target is not a regular file.\n  Invariant: pdd init only updates regular CLAUDE.md / AGENTS.md files inside the repository.\n  Fix: Replace \"{}\" with a regular file or add the 4-line PDD block manually.\n  Rerun: pdd init",
            file.display(),
            file.display()
        ));
    }
    Ok((file.to_path_buf(), Some(st)))
}

fn write_atomic_regular(file: &Path, content: &str, mode: u32) -> Result<(), String> {
    let suffix = &uuid::Uuid::new_v4().simple().to_string()[..12];
    let tmp = PathBuf::from(format!(
        "{}.pdd-tmp-{}-{suffix}",
        file.display(),
        std::process::id()
    ));
    let res = (|| -> Result<(), String> {
        let mut opts = OpenOptions::new();
        opts.write(true).create_new(true);
        open_options_mode(&mut opts, mode);
        let mut f = opts
            .open(&tmp)
            .map_err(|e| format!("{}: {e}", tmp.display()))?;
        f.write_all(content.as_bytes())
            .map_err(|e| format!("{}: {e}", tmp.display()))?;
        drop(f);
        let _ = set_unix_mode(&tmp, mode);
        fs::rename(&tmp, file).map_err(|e| format!("{}: {e}", file.display()))?;
        Ok(())
    })();
    if res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    res
}

fn detect_claude_code(env: &std::collections::BTreeMap<String, String>) -> bool {
    let home = env
        .get("HOME")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(dirs::home_dir)
        .unwrap_or_default();
    let claude_dir = env
        .get("CLAUDE_CONFIG_DIR")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join(".claude"));
    let claude_file = if env.get("CLAUDE_CONFIG_DIR").is_some_and(|s| !s.is_empty()) {
        claude_dir.join(".claude.json")
    } else {
        home.join(".claude.json")
    };
    if !claude_file.as_os_str().is_empty() && claude_file.exists() {
        return true;
    }
    if !claude_dir.as_os_str().is_empty()
        && (claude_dir.join("settings.json").exists() || claude_dir.join("plugins").exists())
    {
        return true;
    }
    crate::skills::executable_on_path("claude", env)
}

fn metadata_mode(meta: &fs::Metadata) -> u32 {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.permissions().mode() & 0o777
    }
    #[cfg(not(unix))]
    {
        let _ = meta;
        0o644
    }
}

fn canonical_key(file: &Path, has_stat: bool) -> PathBuf {
    if has_stat {
        fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf())
    } else if let (Some(parent), Some(name)) = (file.parent(), file.file_name()) {
        fs::canonicalize(parent)
            .map(|p| p.join(name))
            .unwrap_or_else(|_| file.to_path_buf())
    } else {
        file.to_path_buf()
    }
}

fn plan_instruction_content(file: &Path, has_stat: bool) -> Result<(String, bool), String> {
    let old = if has_stat {
        Some(fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?)
    } else {
        None
    };

    let eol = if old.as_deref().is_some_and(|s| s.contains("\r\n")) {
        "\r\n"
    } else {
        "\n"
    };
    let wanted = if eol == "\r\n" {
        PDD_BLOCK.replace('\n', "\r\n")
    } else {
        PDD_BLOCK.to_string()
    };

    let text = match old.as_deref() {
        None => format!("{wanted}{eol}"),
        Some(old_text) => {
            let mut lines: Vec<&str> = old_text
                .split('\n')
                .map(|l| l.trim_end_matches('\r'))
                .collect();
            if old_text.ends_with('\n') || old_text.ends_with('\r') {
                lines.pop();
            }
            let mut start_indexes = Vec::new();
            let mut end_indexes = Vec::new();
            for (idx, line) in lines.iter().enumerate() {
                if *line == START {
                    start_indexes.push(idx);
                }
                if *line == END {
                    end_indexes.push(idx);
                }
            }
            if start_indexes.is_empty() && end_indexes.is_empty() {
                let prefix = if old_text.ends_with('\n') || old_text.ends_with('\r') {
                    old_text.to_string()
                } else {
                    format!("{old_text}{eol}")
                };
                format!("{prefix}{eol}{wanted}{eol}")
            } else if start_indexes.len() == 1
                && end_indexes.len() == 1
                && start_indexes[0] < end_indexes[0]
            {
                let mut replaced: Vec<&str> = Vec::new();
                replaced.extend_from_slice(&lines[..start_indexes[0]]);
                replaced.extend(PDD_BLOCK.split('\n'));
                replaced.extend_from_slice(&lines[end_indexes[0] + 1..]);
                format!("{}{eol}", replaced.join(eol))
            } else {
                return Err(format!(
                    "{}: needs exactly one {START} line followed by one {END} line.\n  Invariant: existing PDD marker blocks must be balanced so surrounding instructions are never corrupted.\n  Fix: Repair or remove the unmatched {START} / {END} marker in {}.\n  Rerun: pdd init",
                    file.display(),
                    file.display()
                ));
            }
        }
    };
    let changed = old.as_deref() != Some(text.as_str());
    Ok((text, changed))
}

pub fn setup_project_with_env(
    cwd: &Path,
    env: &std::collections::BTreeMap<String, String>,
) -> Result<SetupProjectOutcome, String> {
    let abs_root = fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf());
    let agents = cwd.join("AGENTS.md");
    let claude = cwd.join("CLAUDE.md");
    let claude_present = fs::symlink_metadata(&claude).is_ok();

    let mut candidates = vec![agents];
    if claude_present || detect_claude_code(env) {
        candidates.push(claude);
    }

    let mut seen = std::collections::HashSet::new();
    let mut resolved_targets = Vec::new();
    for candidate in candidates {
        let (target, existing_stat) = resolve_writable_target(&candidate, &abs_root)?;
        let key = canonical_key(&target, existing_stat.is_some());
        if seen.insert(key) {
            resolved_targets.push((target, existing_stat));
        }
    }

    let mut plans = Vec::with_capacity(resolved_targets.len());
    for (target, stat) in resolved_targets {
        let (text, changed) = plan_instruction_content(&target, stat.is_some())?;
        plans.push((target, stat, text, changed));
    }

    let mut updated_files = Vec::new();
    for (target, stat, text, changed) in &plans {
        if !*changed {
            continue;
        }
        let mode = stat
            .as_ref()
            .map(metadata_mode)
            .filter(|&m| m != 0)
            .unwrap_or(0o644);
        write_atomic_regular(target, text, mode)?;
        updated_files.push(target.clone());
    }

    let files: Vec<PathBuf> = plans.into_iter().map(|(t, _, _, _)| t).collect();
    let file = files[0].clone();
    let changed = !updated_files.is_empty();
    Ok(SetupProjectOutcome {
        file,
        files,
        updated_files,
        changed,
    })
}

pub fn setup_project(cwd: &Path) -> Result<SetupProjectOutcome, String> {
    let env: std::collections::BTreeMap<String, String> = std::env::vars().collect();
    setup_project_with_env(cwd, &env)
}

pub fn init_project_with_env(
    cwd: &Path,
    env: &std::collections::BTreeMap<String, String>,
) -> Result<InitProjectOutcome, String> {
    let repo_root = git_root(cwd);
    let in_git = repo_root.is_some();
    let root = repo_root.unwrap_or_else(|| cwd.to_path_buf());
    let setup = setup_project_with_env(&root, env)?;
    let stack = detect_project_stack(&root);
    Ok(InitProjectOutcome {
        root,
        in_git,
        file: setup.file,
        files: setup.files,
        updated_files: setup.updated_files,
        changed: setup.changed,
        language: stack.language,
        test_command: stack.test_command,
    })
}

pub fn init_project(cwd: &Path) -> Result<InitProjectOutcome, String> {
    let env: std::collections::BTreeMap<String, String> = std::env::vars().collect();
    init_project_with_env(cwd, &env)
}
