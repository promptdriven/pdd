// Prompt: prompts/cli/prove.prompt.md

//! Repository test command and local virtualenv discovery.

use pdd_infra::fs_safe::{read_safe_utf8, DEFAULT_MAX_FILE_BYTES};
use pdd_infra::git::git_exec;
use pdd_infra::redact::scrub_child_env;
use pdd_infra::subprocess::{
    current_env_map, executable_missing, find_executable_on_path, run_direct_command,
};
use regex::Regex;
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

/// Files that select, configure, or hook into automatic test commands.
pub fn is_test_runner_input(path: &str) -> bool {
    let file_name = path.rsplit('/').next().unwrap_or(path);
    matches!(
        path,
        "package.json"
            | ".cargo/config.toml"
            | ".cargo/config"
            | ".mvn/maven.config"
            | "tox.ini"
            | "package-lock.json"
            | "npm-shrinkwrap.json"
            | "pnpm-lock.yaml"
            | "yarn.lock"
            | "bun.lock"
            | "bun.lockb"
            | "go.mod"
            | "Cargo.toml"
            | "pyproject.toml"
            | "setup.cfg"
            | "uv.lock"
            | "poetry.lock"
            | "setup.py"
            | "requirements.txt"
            | "Gemfile"
            | ".rspec"
            | "run-test.rb"
            | "Rakefile"
            | "Package.swift"
            | "gradlew"
            | "pom.xml"
            | "CTestTestfile.cmake"
            | "CMakeLists.txt"
    ) || path.ends_with("/.cargo/config.toml")
        || path.ends_with("/.cargo/config")
        || matches!(
            file_name,
            "conftest.py"
                | "pytest.ini"
                | ".pytest.ini"
                | "sitecustomize.py"
                | "usercustomize.py"
                | ".npmrc"
                | "settings.gradle"
                | "settings.gradle.kts"
        )
        || VITEST_CONFIG_NAMES.contains(&file_name)
        || file_name.starts_with("jest.config.")
        || file_name.starts_with("build.gradle")
}

pub fn resolve_local_venv_pytest(root: &Path) -> Option<String> {
    let in_git_repo = root.join(".git").exists();
    let candidates: &[(&str, &str)] = if cfg!(windows) {
        &[("Scripts", "pytest.exe"), ("bin", "pytest")]
    } else {
        &[("bin", "pytest")]
    };
    for venv_dir in [".venv", "venv"] {
        let dir_path = root.join(venv_dir);
        let Ok(dst) = fs::symlink_metadata(&dir_path) else {
            continue;
        };
        if dst.file_type().is_symlink() || !dst.file_type().is_dir() {
            continue;
        }
        for (sub, exe) in candidates {
            let bin_dir = dir_path.join(sub);
            let candidate = bin_dir.join(exe);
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
            let rel = format!("{venv_dir}/{sub}/{exe}");
            if in_git_repo {
                let tracked = git_exec(root, &["ls-files", "--error-unmatch", "--", &rel]);
                if tracked.status_code() != Some(1) {
                    continue;
                }
            }
            return Some(rel);
        }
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
    let Some(python) = find_executable_on_path("python3", env).filter(|path| path.is_absolute())
    else {
        return false;
    };
    let Ok(real_python) = python.canonicalize() else {
        return false;
    };
    let Ok(real_root) = root.canonicalize() else {
        return false;
    };
    if real_python.starts_with(&real_root) || python.starts_with(&real_root) {
        return false;
    }
    let Some(bin) = python.to_str() else {
        return false;
    };
    let Some(neutral_cwd) = real_python.parent() else {
        return false;
    };
    let res = run_direct_command(
        bin,
        &[
            "-I".to_string(),
            "-S".to_string(),
            "-c".to_string(),
            "import importlib.machinery, site, sys, sysconfig; paths = [sysconfig.get_path('purelib'), sysconfig.get_path('platlib'), site.getusersitepackages()]; sys.exit(0 if importlib.machinery.PathFinder.find_spec('pytest', paths) else 1)".to_string(),
        ],
        neutral_cwd,
        &scrub_child_env(env),
        5_000,
    );
    res.exit_code() == Some(0)
}

const VITEST_CONFIG_NAMES: &[&str] = &[
    "vitest.config.ts",
    "vitest.config.mts",
    "vitest.config.cts",
    "vitest.config.js",
    "vitest.config.mjs",
    "vitest.config.cjs",
];

fn has_vitest_config(root: &Path) -> bool {
    VITEST_CONFIG_NAMES
        .iter()
        .any(|name| root.join(name).exists())
}

fn pkg_has_dep(pkg: &Value, name: &str) -> bool {
    pkg.get("dependencies")
        .and_then(Value::as_object)
        .is_some_and(|m| m.contains_key(name))
        || pkg
            .get("devDependencies")
            .and_then(Value::as_object)
            .is_some_and(|m| m.contains_key(name))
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
    detect_with_local_pytest(root, env, probe, root)
}

/// Read manifests from the selected snapshot and validate optional launchers at their source.
pub fn detect_with_local_pytest(
    root: &Path,
    env: &BTreeMap<String, String>,
    probe: Option<&dyn Fn(&str) -> bool>,
    local_root: &Path,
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
            if pkg_has_dep(&pkg, "vitest") || has_vitest_config(root) {
                return Some("npx vitest run".to_string());
            }
            if pkg_has_dep(&pkg, "jest") {
                return Some("npx jest".to_string());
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
        let prefix = if root.join("src").exists() && !cfg!(windows) {
            "PYTHONPATH=src "
        } else {
            ""
        };
        if let Some(venv_pytest) = resolve_local_venv_pytest(local_root) {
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
            let prefix = if root.join("src").exists() && !cfg!(windows) {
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
    if root.join("build.gradle").exists() || root.join("build.gradle.kts").exists() {
        return Some("gradle test".into());
    }
    if root.join("pom.xml").exists() {
        return Some("mvn test".to_string());
    }
    if root.join("CTestTestfile.cmake").exists() || root.join("CMakeLists.txt").exists() {
        return Some("ctest".to_string());
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::TempDir;

    #[test]
    fn detects_js_rust_go_and_python_runners() {
        let env = BTreeMap::new();

        let d_npm = TempDir::new().unwrap();
        fs::write(
            d_npm.path().join("package.json"),
            r#"{"scripts":{"test":"node --test"}}"#,
        )
        .unwrap();
        assert_eq!(
            detect_repo_test_command_with_probe(d_npm.path(), &env, None).as_deref(),
            Some("npm test")
        );
        fs::write(d_npm.path().join("pnpm-lock.yaml"), "").unwrap();
        assert_eq!(
            detect_repo_test_command_with_probe(d_npm.path(), &env, None).as_deref(),
            Some("pnpm test")
        );

        let d_vitest = TempDir::new().unwrap();
        fs::write(d_vitest.path().join("package.json"), r#"{}"#).unwrap();
        fs::write(d_vitest.path().join("vitest.config.ts"), "").unwrap();
        assert_eq!(
            detect_repo_test_command_with_probe(d_vitest.path(), &env, None).as_deref(),
            Some("npx vitest run")
        );

        let d_rs = TempDir::new().unwrap();
        fs::write(d_rs.path().join("Cargo.toml"), "[package]\nname='x'\n").unwrap();
        assert_eq!(
            detect_repo_test_command_with_probe(d_rs.path(), &env, None).as_deref(),
            Some("cargo test")
        );

        let d_go = TempDir::new().unwrap();
        fs::write(d_go.path().join("go.mod"), "module example.com/x\n").unwrap();
        assert_eq!(
            detect_repo_test_command_with_probe(d_go.path(), &env, None).as_deref(),
            Some("go test ./...")
        );

        let d_py = TempDir::new().unwrap();
        fs::write(d_py.path().join("pyproject.toml"), "[tool.uv]\n").unwrap();
        fs::create_dir_all(d_py.path().join("src")).unwrap();
        let probe = |bin: &str| bin == "uv";
        assert_eq!(
            detect_repo_test_command_with_probe(d_py.path(), &env, Some(&probe)).as_deref(),
            Some(if cfg!(windows) {
                "uv run pytest"
            } else {
                "PYTHONPATH=src uv run pytest"
            })
        );
    }

    #[test]
    fn prefers_untracked_local_venv_pytest() {
        let d = TempDir::new().unwrap();
        fs::write(d.path().join("pyproject.toml"), "[project]\nname='demo'\n").unwrap();
        let venv_bin = d.path().join(".venv/bin");
        fs::create_dir_all(&venv_bin).unwrap();
        fs::write(venv_bin.join("pytest"), "#!/bin/sh\n").unwrap();
        assert_eq!(
            resolve_local_venv_pytest(d.path()).as_deref(),
            Some(".venv/bin/pytest")
        );
    }

    #[cfg(unix)]
    #[test]
    fn discovery_does_not_execute_a_checkout_local_python() {
        use std::os::unix::fs::PermissionsExt;

        let repo = TempDir::new().unwrap();
        let bin = repo.path().join("python3");
        let marker = repo.path().join("ran-python");
        fs::write(
            repo.path().join("pyproject.toml"),
            "[project]\nname='demo'\n",
        )
        .unwrap();
        fs::write(&bin, format!("#!/bin/sh\n: > '{}'\n", marker.display())).unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        let env = BTreeMap::from([("PATH".to_string(), repo.path().display().to_string())]);
        assert_eq!(
            detect_repo_test_command_with_env(repo.path(), &env).as_deref(),
            Some("pytest")
        );
        assert!(!marker.exists());
    }

    #[test]
    fn gradle_without_a_wrapper_uses_path_and_wrapper_wins() {
        for build in ["build.gradle", "build.gradle.kts"] {
            let repo = tempfile::tempdir().unwrap();
            fs::write(repo.path().join(build), "").unwrap();
            assert_eq!(
                detect_repo_test_command(repo.path()).as_deref(),
                Some("gradle test")
            );
            fs::write(repo.path().join("gradlew"), "").unwrap();
            assert_eq!(
                detect_repo_test_command(repo.path()).as_deref(),
                Some("./gradlew test")
            );
        }
    }
}
