//! Environment-aware repository test command detection and safe worktree
//! dependency directory symlinking (PR #3750).

use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_exec;
use pdd_infra::subprocess::{current_env_map, executable_missing, run_direct_command};
use regex::Regex;
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

const LOCAL_DEP_DIRS: &[&str] = &["node_modules", ".venv", "venv"];

fn dep_manifest_or_lockfile_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?:^|/)(?:package\.json|package-lock\.json|npm-shrinkwrap\.json|pnpm-lock\.yaml|yarn\.lock|bun\.lockb?|pyproject\.toml|poetry\.lock|uv\.lock|Pipfile(?:\.lock)?|setup\.(?:py|cfg)|requirements(?:[-_.][^/]*)?\.txt)$").expect("re")
    })
}

fn resolve_safe_local_venv_pytest(root: &Path) -> Option<String> {
    let in_git_repo = root.join(".git").exists();
    for venv_dir in [".venv", "venv"] {
        let dir_path = root.join(venv_dir);
        let bin_dir = dir_path.join("bin");
        let candidate = bin_dir.join("pytest");
        let Ok(dst) = fs::symlink_metadata(&dir_path) else {
            continue;
        };
        if dst.file_type().is_symlink() || !dst.file_type().is_dir() {
            continue;
        }
        let Ok(bst) = fs::symlink_metadata(&bin_dir) else {
            continue;
        };
        if bst.file_type().is_symlink() || !bst.file_type().is_dir() {
            continue;
        }
        let Ok(fst) = fs::symlink_metadata(&candidate) else {
            continue;
        };
        if fst.file_type().is_symlink() || !fst.file_type().is_file() {
            continue;
        }
        if in_git_repo {
            let rel = format!("{venv_dir}/bin/pytest");
            let tracked = git_exec(root, &["ls-files", "--error-unmatch", "--", &rel]);
            if tracked.status_code() != Some(1) {
                continue;
            }
        }
        return Some(format!("{venv_dir}/bin/pytest"));
    }
    None
}

fn can_execute_bin(
    bin: &str,
    root: &Path,
    env: &BTreeMap<String, String>,
    probe: Option<&dyn Fn(&str) -> bool>,
) -> bool {
    if let Some(p) = probe {
        return p(bin);
    }
    !executable_missing(bin, root, env)
}

fn python3_has_pytest(
    root: &Path,
    env: &BTreeMap<String, String>,
    probe: Option<&dyn Fn(&str) -> bool>,
) -> bool {
    if let Some(p) = probe {
        return p("python3 -m pytest");
    }
    if !can_execute_bin("python3", root, env, None) {
        return false;
    }
    let res = run_direct_command(
        "python3",
        &[
            "-c".to_string(),
            "import importlib.util, sys; sys.exit(0 if importlib.util.find_spec(\"pytest\") else 1)".to_string(),
        ],
        root,
        env,
        5_000,
    );
    res.exit_code() == Some(0)
}

/// Detect the repository's default test command using the current process environment.
pub fn detect_repo_test_command(root: &Path) -> Option<String> {
    let env = current_env_map();
    detect_repo_test_command_with_env(root, &env)
}

/// Detect the repository's default test command, honoring `env` PATH and safe local venvs.
pub fn detect_repo_test_command_with_env(
    root: &Path,
    env: &BTreeMap<String, String>,
) -> Option<String> {
    detect_repo_test_command_with_probe(root, env, None)
}

/// Detect the repository's default test command with an optional custom binary probe (for tests).
pub fn detect_repo_test_command_with_probe(
    root: &Path,
    env: &BTreeMap<String, String>,
    probe: Option<&dyn Fn(&str) -> bool>,
) -> Option<String> {
    static UV_TOOL_RE: OnceLock<Regex> = OnceLock::new();
    static POETRY_TOOL_RE: OnceLock<Regex> = OnceLock::new();
    static RSPEC_RE: OnceLock<Regex> = OnceLock::new();

    if let Some(pkg_raw) = read_safe_utf8(root, "package.json", DEFAULT_MAX_FILE_BYTES) {
        if let Ok(pkg) = serde_json::from_str::<Value>(&pkg_raw) {
            let test_script = pkg
                .get("scripts")
                .and_then(|s| s.get("test"))
                .and_then(Value::as_str)
                .map(str::trim)
                .unwrap_or("");
            if !test_script.is_empty()
                && !test_script
                    .to_ascii_lowercase()
                    .contains("no test specified")
            {
                if root.join("pnpm-lock.yaml").exists() {
                    return Some("pnpm test".to_string());
                }
                if root.join("yarn.lock").exists() {
                    return Some("yarn test".to_string());
                }
                if root.join("bun.lock").exists() || root.join("bun.lockb").exists() {
                    return Some("bun run test".to_string());
                }
                return Some("npm test".to_string());
            }
            let has_vitest = pkg
                .get("dependencies")
                .and_then(|d| d.get("vitest"))
                .is_some()
                || pkg
                    .get("devDependencies")
                    .and_then(|d| d.get("vitest"))
                    .is_some();
            if has_vitest {
                return Some("npx vitest run".to_string());
            }
            if root.join("bun.lock").exists() || root.join("bun.lockb").exists() {
                return Some("bun test".to_string());
            }
        }
    }
    if root.join("go.mod").exists() {
        return Some("go test ./...".to_string());
    }
    if root.join("Cargo.toml").exists() {
        return Some("cargo test".to_string());
    }
    if root.join("pyproject.toml").exists()
        || root.join("pytest.ini").exists()
        || root.join("setup.cfg").exists()
        || root.join("conftest.py").exists()
    {
        let prefix = if root.join("src").exists() {
            "PYTHONPATH=src "
        } else {
            ""
        };
        if let Some(venv_pytest) = resolve_safe_local_venv_pytest(root) {
            return Some(format!("{prefix}{venv_pytest}"));
        }
        let pyproject_text =
            read_safe_utf8(root, "pyproject.toml", DEFAULT_MAX_FILE_BYTES).unwrap_or_default();
        let uv_re = UV_TOOL_RE.get_or_init(|| Regex::new(r"(?i)\[tool\.uv\b").expect("re"));
        if (root.join("uv.lock").exists() || uv_re.is_match(&pyproject_text))
            && can_execute_bin("uv", root, env, probe)
        {
            return Some(format!("{prefix}uv run pytest"));
        }
        let poetry_re =
            POETRY_TOOL_RE.get_or_init(|| Regex::new(r"(?i)\[tool\.poetry\b").expect("re"));
        if (root.join("poetry.lock").exists() || poetry_re.is_match(&pyproject_text))
            && can_execute_bin("poetry", root, env, probe)
        {
            return Some(format!("{prefix}poetry run pytest"));
        }
        if !can_execute_bin("pytest", root, env, probe) && python3_has_pytest(root, env, probe) {
            return Some(format!("{prefix}python3 -m pytest"));
        }
        return Some(format!("{prefix}pytest"));
    }
    if root.join("setup.py").exists() || root.join("requirements.txt").exists() {
        let test_dir = if root.join("tests").exists() {
            Some("tests")
        } else if root.join("test").exists() {
            Some("test")
        } else {
            None
        };
        if let Some(dir) = test_dir {
            let prefix = if root.join("src").exists() {
                "PYTHONPATH=src "
            } else {
                ""
            };
            return Some(format!("{prefix}python3 -m unittest discover -s {dir}"));
        }
    }
    if root.join("Gemfile").exists() {
        let gemfile = read_safe_utf8(root, "Gemfile", DEFAULT_MAX_FILE_BYTES).unwrap_or_default();
        let rspec_re = RSPEC_RE.get_or_init(|| Regex::new(r"(?i)\brspec\b").expect("re"));
        if root.join(".rspec").exists() || root.join("spec").exists() || rspec_re.is_match(&gemfile)
        {
            return Some("bundle exec rspec".to_string());
        }
    }
    if root.join("run-test.rb").exists() {
        return Some("ruby run-test.rb".to_string());
    }
    if root.join("Rakefile").exists() && (root.join("test").exists() || root.join("spec").exists())
    {
        return Some("rake test".to_string());
    }
    if root.join("Package.swift").exists() {
        return Some("swift test".to_string());
    }
    if root.join("gradlew").exists() {
        return Some("./gradlew test".to_string());
    }
    if root.join("pom.xml").exists() {
        return Some("mvn test".to_string());
    }
    if root.join("CTestTestfile.cmake").exists() || root.join("CMakeLists.txt").exists() {
        return Some("ctest".to_string());
    }
    None
}

pub(crate) fn symlink_local_dependency_dirs(
    root: &Path,
    worktrees: &[&Path],
    changed_from_base: &[String],
) -> (Vec<PathBuf>, Vec<String>) {
    if changed_from_base
        .iter()
        .any(|f| dep_manifest_or_lockfile_re().is_match(f))
    {
        return (Vec::new(), Vec::new());
    }
    let Ok(root_real) = fs::canonicalize(root) else {
        return (Vec::new(), Vec::new());
    };
    let mut links = Vec::new();
    let mut dirs = Vec::new();
    for dir_name in LOCAL_DEP_DIRS {
        let src_path = root_real.join(dir_name);
        let Ok(src_meta) = fs::symlink_metadata(&src_path) else {
            continue;
        };
        if src_meta.file_type().is_symlink() || !src_meta.file_type().is_dir() {
            continue;
        }
        let tracked = git_exec(&root_real, &["ls-files", "--error-unmatch", "--", dir_name]);
        if tracked.ok() {
            continue;
        }
        let mut linked_any = false;
        for wt in worktrees {
            let dst_path = wt.join(dir_name);
            if fs::symlink_metadata(&dst_path).is_ok() {
                continue;
            }
            if symlink(&src_path, &dst_path).is_ok() {
                links.push(dst_path);
                linked_any = true;
            }
        }
        if linked_any {
            dirs.push((*dir_name).to_string());
        }
    }
    (links, dirs)
}

fn symlink(src: &Path, dst: &Path) -> std::io::Result<()> {
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(src, dst)
    }
    #[cfg(windows)]
    {
        if src.is_dir() {
            std::os::windows::fs::symlink_dir(src, dst)
        } else {
            std::os::windows::fs::symlink_file(src, dst)
        }
    }
}
