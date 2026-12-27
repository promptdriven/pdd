// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::patch_store::{safe, Files};
use pdd_core::code_jit::Binding;
use pdd_infra::path::is_canonical_repo_path;
use std::{
    collections::BTreeSet,
    fs,
    io::{self, Read},
    path::{Path, PathBuf},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Language {
    Rust,
    JsTs,
    Python,
    Go,
    Java,
    CSharp,
    Cpp,
    Swift,
    Kotlin,
}

impl Language {
    pub fn label(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::JsTs => "javascript/typescript",
            Self::Python => "python",
            Self::Go => "go",
            Self::Java => "java",
            Self::CSharp => "csharp",
            Self::Cpp => "cpp",
            Self::Swift => "swift",
            Self::Kotlin => "kotlin",
        }
    }

    fn is_compiled_native(self) -> bool {
        matches!(
            self,
            Self::Rust | Self::Go | Self::Cpp | Self::Swift | Self::CSharp
        )
    }
}

pub fn extension_language(path: &str) -> Option<Language> {
    match Path::new(path).extension().and_then(|s| s.to_str()) {
        Some("rs") => Some(Language::Rust),
        Some("js" | "cjs" | "mjs" | "jsx" | "ts" | "tsx" | "mts" | "cts") => Some(Language::JsTs),
        Some("py") => Some(Language::Python),
        Some("go") => Some(Language::Go),
        Some("java") => Some(Language::Java),
        Some("cs") => Some(Language::CSharp),
        Some("cpp" | "cc" | "cxx" | "hpp" | "h") => Some(Language::Cpp),
        Some("swift") => Some(Language::Swift),
        Some("kt" | "kts") => Some(Language::Kotlin),
        _ => None,
    }
}

pub fn manifest_language(filename: &str) -> Option<Language> {
    if filename.ends_with(".csproj") || filename.ends_with(".sln") {
        return Some(Language::CSharp);
    }
    match filename {
        "Cargo.toml" => Some(Language::Rust),
        "package.json" | "tsconfig.json" | "deno.json" | "deno.jsonc" | "bun.lock"
        | "bun.lockb" => Some(Language::JsTs),
        "pyproject.toml" | "setup.py" | "setup.cfg" | "requirements.txt" | "Pipfile"
        | "poetry.lock" => Some(Language::Python),
        "go.mod" => Some(Language::Go),
        "pom.xml" | "build.gradle" | "settings.gradle" => Some(Language::Java),
        "Directory.Build.props" => Some(Language::CSharp),
        "CMakeLists.txt" | "meson.build" => Some(Language::Cpp),
        "Package.swift" => Some(Language::Swift),
        _ => None,
    }
}

fn matches_versioned(name: &str, prefix: &str) -> bool {
    if name == prefix {
        return true;
    }
    let Some(rest) = name.strip_prefix(prefix) else {
        return false;
    };
    if rest.is_empty() {
        return false;
    }
    let bytes = rest.as_bytes();
    let starts_valid = bytes[0].is_ascii_digit()
        || (matches!(bytes[0], b'.' | b'-') && bytes.get(1).is_some_and(u8::is_ascii_digit));
    starts_valid
        && bytes
            .iter()
            .all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'-' | b'_'))
}

fn extract_program(argv: &[String]) -> io::Result<Option<(&str, String)>> {
    let Some(first) = argv.first() else {
        return Ok(None);
    };
    let mut raw = first.as_str();
    let mut program = Path::new(raw)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(raw);
    let mut idx = 1usize;
    if matches!(program.to_ascii_lowercase().as_str(), "env" | "env.exe") {
        let mut found = None;
        while let Some(arg) = argv.get(idx) {
            idx += 1;
            if arg == "-S" || arg.starts_with("-S") || arg.starts_with("--split-string") {
                return Err(io::Error::other(
                    "foreign language: env split-string is not allowed",
                ));
            }
            if arg == "-u" || arg == "--unset" {
                idx += 1;
                continue;
            }
            if arg == "--" {
                if let Some(next) = argv.get(idx) {
                    found = Some(next.as_str());
                }
                break;
            }
            if arg.starts_with('-') || arg.contains('=') {
                continue;
            }
            found = Some(arg.as_str());
            break;
        }
        let Some(wrapped) = found else {
            return Err(io::Error::other(
                "foreign language: env wrapper missing target command",
            ));
        };
        raw = wrapped;
        program = Path::new(raw)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(raw);
    }
    let lower = program.to_ascii_lowercase();
    let normalized = lower
        .strip_suffix(".exe")
        .or_else(|| lower.strip_suffix(".cmd"))
        .or_else(|| lower.strip_suffix(".bat"))
        .unwrap_or(&lower)
        .to_string();
    Ok(Some((raw, normalized)))
}

fn program_language(normalized: &str) -> Option<Language> {
    if matches!(normalized, "cargo" | "rustc") {
        return Some(Language::Rust);
    }
    if matches!(
        normalized,
        "node"
            | "nodejs"
            | "npm"
            | "npx"
            | "pnpm"
            | "yarn"
            | "bun"
            | "deno"
            | "tsx"
            | "tsc"
            | "esbuild"
            | "vite"
    ) || matches_versioned(normalized, "node")
        || matches_versioned(normalized, "nodejs")
    {
        return Some(Language::JsTs);
    }
    if matches!(
        normalized,
        "python" | "python3" | "pypy" | "pypy3" | "pytest" | "uv" | "poetry" | "pip" | "pip3"
    ) || matches_versioned(normalized, "python")
        || matches_versioned(normalized, "pypy")
        || matches_versioned(normalized, "pip")
    {
        return Some(Language::Python);
    }
    if matches_versioned(normalized, "go") {
        return Some(Language::Go);
    }
    if matches!(
        normalized,
        "java" | "javac" | "mvn" | "mvnw" | "gradle" | "gradlew"
    ) || matches_versioned(normalized, "java")
        || matches_versioned(normalized, "javac")
    {
        return Some(Language::Java);
    }
    if matches_versioned(normalized, "dotnet") {
        return Some(Language::CSharp);
    }
    if matches!(
        normalized,
        "g++" | "clang++" | "c++" | "gcc" | "clang" | "cc" | "cmake" | "make" | "ninja" | "meson"
    ) || matches_versioned(normalized, "g++")
        || matches_versioned(normalized, "clang++")
        || matches_versioned(normalized, "gcc")
        || matches_versioned(normalized, "clang")
    {
        return Some(Language::Cpp);
    }
    if matches_versioned(normalized, "swift") || matches_versioned(normalized, "swiftc") {
        return Some(Language::Swift);
    }
    if matches_versioned(normalized, "kotlin") || matches_versioned(normalized, "kotlinc") {
        return Some(Language::Kotlin);
    }
    None
}

pub fn command_language(argv: &[String]) -> Option<Language> {
    let (_, normalized) = extract_program(argv).ok()??;
    program_language(&normalized)
}

fn is_disallowed_shell_or_foreign_tool(normalized: &str) -> bool {
    matches!(
        normalized,
        "sh" | "bash"
            | "zsh"
            | "dash"
            | "fish"
            | "ksh"
            | "csh"
            | "tcsh"
            | "ash"
            | "cmd"
            | "powershell"
            | "pwsh"
            | "awk"
            | "gawk"
            | "mawk"
            | "nawk"
            | "sed"
            | "rscript"
            | "julia"
            | "elixir"
            | "erl"
            | "tclsh"
            | "curl"
            | "wget"
            | "nc"
            | "ncat"
            | "netcat"
            | "socat"
            | "ssh"
            | "scp"
            | "rsync"
            | "eval"
            | "exec"
    ) || matches_versioned(normalized, "ruby")
        || matches_versioned(normalized, "perl")
        || matches_versioned(normalized, "php")
        || matches_versioned(normalized, "lua")
}

fn is_build_output_dir_artifact(raw_program: &str, project: &BTreeSet<Language>) -> bool {
    if !project.is_empty() && !project.iter().any(|l| l.is_compiled_native()) {
        return false;
    }
    if raw_program.starts_with('/')
        || raw_program.starts_with('\\')
        || raw_program.contains(':')
        || !raw_program.contains('/')
    {
        return false;
    }
    let rel = raw_program.strip_prefix("./").unwrap_or(raw_program);
    if !is_canonical_repo_path(rel) {
        return false;
    }
    let Some(first_dir) = rel.split('/').next() else {
        return false;
    };
    if !matches!(
        first_dir,
        "target" | "build" | ".build" | "bin" | "out" | "dist"
    ) {
        return false;
    }
    let ext = Path::new(rel)
        .extension()
        .and_then(|s| s.to_str())
        .map(|s| s.to_ascii_lowercase());
    !matches!(
        ext.as_deref(),
        Some(
            "py" | "js"
                | "mjs"
                | "cjs"
                | "ts"
                | "tsx"
                | "mts"
                | "cts"
                | "rb"
                | "pl"
                | "php"
                | "lua"
                | "sh"
                | "bash"
                | "zsh"
                | "ps1"
                | "bat"
                | "cmd"
        )
    )
}

fn is_project_compiled_artifact(
    raw_program: &str,
    normalized: &str,
    project: &BTreeSet<Language>,
) -> bool {
    if is_build_output_dir_artifact(raw_program, project) {
        return true;
    }
    if !project.is_empty() && !project.iter().any(|l| l.is_compiled_native()) {
        return false;
    }
    if raw_program.starts_with('/')
        || raw_program.starts_with('\\')
        || raw_program.contains(':')
        || !raw_program.contains('/')
    {
        return false;
    }
    let rel = raw_program.strip_prefix("./").unwrap_or(raw_program);
    if !is_canonical_repo_path(rel) {
        return false;
    }
    if program_language(normalized).is_some() || is_disallowed_shell_or_foreign_tool(normalized) {
        return false;
    }
    let ext = Path::new(rel)
        .extension()
        .and_then(|s| s.to_str())
        .map(|s| s.to_ascii_lowercase());
    !matches!(
        ext.as_deref(),
        Some(
            "py" | "js"
                | "mjs"
                | "cjs"
                | "ts"
                | "tsx"
                | "mts"
                | "cts"
                | "rb"
                | "pl"
                | "php"
                | "lua"
                | "sh"
                | "bash"
                | "zsh"
                | "ps1"
                | "bat"
                | "cmd"
        )
    )
}

fn skip_dir_for_language_scan(part: &str) -> bool {
    matches!(
        part,
        ".git"
            | ".pdd"
            | ".github"
            | "target"
            | "node_modules"
            | ".venv"
            | "venv"
            | "__pycache__"
            | ".pytest_cache"
            | "dist"
            | "build"
            | "prompts"
            | "user_stories"
            | "contracts"
            | "docs"
    )
}

pub fn detect_project_languages(
    copy: &Path,
    owner: Option<&str>,
    known_owned: &[String],
) -> io::Result<BTreeSet<Language>> {
    let mut languages = BTreeSet::new();
    for path in known_owned {
        if let Some(lang) = extension_language(path) {
            languages.insert(lang);
        }
    }
    let mut dirs = vec![PathBuf::new()];
    while let Some(dir) = dirs.pop() {
        let entries = match fs::read_dir(copy.join(&dir)) {
            Ok(entries) => entries,
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::PermissionDenied
                ) =>
            {
                continue
            }
            Err(e) => return Err(e),
        };
        for entry in entries {
            let entry = entry?;
            let name = entry.file_name();
            let Some(name_str) = name.to_str() else {
                continue;
            };
            let rel = dir.join(&name);
            let Some(rel_str) = rel.to_str() else {
                continue;
            };
            let rel_slash = rel_str.replace(std::path::MAIN_SEPARATOR, "/");
            if !safe(&rel_slash) {
                continue;
            }
            let ty = entry.file_type()?;
            if ty.is_dir() {
                if !skip_dir_for_language_scan(name_str) {
                    dirs.push(rel);
                }
            } else if ty.is_file() {
                if let Some(lang) = manifest_language(name_str) {
                    languages.insert(lang);
                }
                if let Some(lang) = extension_language(&rel_slash) {
                    let newly_owned_by_target = owner.is_some_and(|o| {
                        !known_owned.contains(&rel_slash) && has_owner_header(&entry.path(), o)
                    });
                    if !newly_owned_by_target {
                        languages.insert(lang);
                    }
                }
            }
        }
    }
    if let Ok(existing_targets) = super::process::targets(copy) {
        for (target_owner, target) in existing_targets {
            if owner.is_some_and(|o| o == target_owner) && known_owned.is_empty() {
                continue;
            }
            if super::process::interpret_only(&target) {
                continue;
            }
            if let Ok(bound) = super::process::parse_binding(&target) {
                if let Some(lang) = command_language(&bound.build) {
                    languages.insert(lang);
                }
                if let Some(lang) = command_language(&bound.start) {
                    languages.insert(lang);
                }
            }
        }
    }
    Ok(languages)
}

pub(super) fn has_owner_header_bytes(bytes: &[u8], owner: &str) -> bool {
    let slice = &bytes[..bytes.len().min(4096)];
    let Ok(head) = std::str::from_utf8(slice) else {
        return false;
    };
    let needle = format!("Prompt: {owner}");
    head.lines().any(|line| {
        let trimmed = line.trim();
        trimmed
            .strip_prefix("//")
            .or_else(|| trimmed.strip_prefix('#'))
            .is_some_and(|rest| rest.trim() == needle)
    })
}

pub(super) fn has_owner_header(path: &Path, owner: &str) -> bool {
    let Ok(mut file) = fs::File::open(path) else {
        return false;
    };
    let mut buf = [0u8; 4096];
    let Ok(n) = file.read(&mut buf) else {
        return false;
    };
    has_owner_header_bytes(&buf[..n], owner)
}

fn format_languages(languages: &BTreeSet<Language>) -> String {
    languages
        .iter()
        .map(|l| l.label())
        .collect::<Vec<_>>()
        .join(", ")
}

fn validate_command_argv(
    argv: &[String],
    is_build: bool,
    project: &BTreeSet<Language>,
) -> io::Result<bool> {
    let Some((raw, normalized)) = extract_program(argv)? else {
        return Ok(false);
    };
    let expected = if project.is_empty() {
        "supported".to_string()
    } else {
        format_languages(project)
    };
    // Check explicit compiled build-output artifacts (such as `target/debug/node` in a Rust
    // project) before applying interpreter-name classification.
    if !is_build && is_build_output_dir_artifact(raw, project) {
        return Ok(true);
    }
    if let Some(lang) = program_language(&normalized) {
        if !project.is_empty() && !project.contains(&lang) {
            return Err(io::Error::other(format!(
                "foreign language: candidate command uses {} ({normalized}) in a {expected} project",
                lang.label()
            )));
        }
        return Ok(false);
    }
    if is_disallowed_shell_or_foreign_tool(&normalized) {
        return Err(io::Error::other(format!(
            "foreign language: disallowed command ({normalized}) in a {expected} project"
        )));
    }
    if !is_build && is_project_compiled_artifact(raw, &normalized, project) {
        return Ok(true);
    }
    Err(io::Error::other(format!(
        "foreign language: unsupported command ({normalized}) in a {expected} project"
    )))
}

/// If `argv` launches a project-relative compiled native artifact (rather than an
/// allowlisted interpreter or runtime), returns its normalized relative path inside
/// the workspace so `validate_binding` can prove the build command produced it freshly.
pub(super) fn native_start_artifact_path(
    argv: &[String],
    project: &BTreeSet<Language>,
) -> io::Result<Option<String>> {
    let Some((raw, _)) = extract_program(argv)? else {
        return Ok(None);
    };
    if !validate_command_argv(argv, false, project)? {
        return Ok(None);
    }
    let normalized = raw.replace('\\', "/");
    let stripped = normalized.trim_start_matches("./");
    Ok(Some(stripped.to_owned()))
}

pub fn validate_candidate_languages(
    project: &BTreeSet<Language>,
    files: &Files,
    binding: &Binding,
) -> io::Result<()> {
    if !project.is_empty() {
        let expected = format_languages(project);
        for path in files.keys() {
            if path == "pdd.json" {
                continue;
            }
            if let Some(lang) = extension_language(path) {
                if !project.contains(&lang) {
                    return Err(io::Error::other(format!(
                        "foreign language: candidate writes {} ({path}) in a {expected} project",
                        lang.label()
                    )));
                }
            }
        }
    }
    validate_command_argv(&binding.build, true, project)?;
    let start_is_native = validate_command_argv(&binding.start, false, project)?;
    if start_is_native && binding.build.is_empty() {
        return Err(io::Error::other(
            "native start artifact requires a build command",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_rust_js_and_python_projects_and_rejects_foreign_candidates() {
        let tmp = tempfile::tempdir().unwrap();
        let rust_dir = tmp.path().join("rust");
        fs::create_dir_all(rust_dir.join("src")).unwrap();
        fs::write(rust_dir.join("Cargo.toml"), "[package]\nname = \"demo\"\n").unwrap();
        fs::write(rust_dir.join("src/lib.rs"), "pub fn ok() {}\n").unwrap();
        let rust_langs = detect_project_languages(&rust_dir, None, &[]).unwrap();
        assert_eq!(rust_langs, BTreeSet::from([Language::Rust]));

        let py_files = Files::from([("src/add.py".into(), "# Prompt: p\n".into())]);
        let py_binding = Binding {
            kind: "cli".into(),
            build: vec![],
            start: vec!["python3".into(), "src/add.py".into()],
            env: vec![],
        };
        let err = validate_candidate_languages(&rust_langs, &py_files, &py_binding)
            .unwrap_err()
            .to_string();
        assert!(err.contains("foreign language"), "{err}");

        let rs_files = Files::from([("src/add.rs".into(), "// Prompt: p\n".into())]);
        let rs_binding = Binding {
            kind: "cli".into(),
            build: vec!["cargo".into(), "build".into()],
            start: vec!["target/debug/demo".into()],
            env: vec![],
        };
        assert!(validate_candidate_languages(&rust_langs, &rs_files, &rs_binding).is_ok());

        // Matching file but foreign start command (e.g. python3 in a JS project) is still rejected.
        let js_langs = BTreeSet::from([Language::JsTs]);
        let js_files = Files::from([("add.js".into(), "// Prompt: p\n".into())]);
        let err = validate_candidate_languages(&js_langs, &js_files, &py_binding)
            .unwrap_err()
            .to_string();
        assert!(err.contains("foreign language"), "{err}");
    }

    #[test]
    fn rejects_versioned_foreign_interpreters_shells_and_unknown_commands() {
        let rust_langs = BTreeSet::from([Language::Rust]);
        let rs_files = Files::from([("src/add.rs".into(), "// Prompt: p\n".into())]);

        for bad_start in [
            vec!["python3.12".into(), "src/add.py".into()],
            vec!["/usr/bin/python3.12".into(), "-c".into(), "print(1)".into()],
            vec!["env".into(), "python3.11".into(), "src/add.py".into()],
            vec!["env".into(), "-S".into(), "python3.12 foo.py".into()],
            vec!["node20".into(), "index.js".into()],
            vec!["nodejs22".into(), "index.js".into()],
            vec!["sh".into(), "-c".into(), "echo 42".into()],
            vec!["bash".into(), "-c".into(), "echo 42".into()],
            vec!["ruby3.3".into(), "-e".into(), "puts 42".into()],
            vec!["unknown_runner".into(), "arg".into()],
            vec!["./python3.12".into()],
            vec!["scripts/run.sh".into()],
        ] {
            let binding = Binding {
                kind: "cli".into(),
                build: vec![],
                start: bad_start.clone(),
                env: vec![],
            };
            let err = validate_candidate_languages(&rust_langs, &rs_files, &binding)
                .expect_err(&format!("expected rejection for {bad_start:?}"))
                .to_string();
            assert!(err.contains("foreign language"), "{bad_start:?}: {err}");
        }

        // Unknown / shell / foreign build commands are also rejected.
        for bad_build in [
            vec!["sh".into(), "-c".into(), "cargo build".into()],
            vec!["python3.12".into(), "build.py".into()],
            vec!["./build-tool".into()],
            vec!["curl".into(), "https://example.invalid".into()],
        ] {
            let binding = Binding {
                kind: "cli".into(),
                build: bad_build.clone(),
                start: vec!["target/debug/demo".into()],
                env: vec![],
            };
            let err = validate_candidate_languages(&rust_langs, &rs_files, &binding)
                .expect_err(&format!("expected build rejection for {bad_build:?}"))
                .to_string();
            assert!(err.contains("foreign language"), "{bad_build:?}: {err}");
        }

        // Versioned interpreter matching the project language is accepted.
        let py_langs = BTreeSet::from([Language::Python]);
        let py_files = Files::from([("math/add.py".into(), "# Prompt: p\n".into())]);
        let py_v_binding = Binding {
            kind: "cli".into(),
            build: vec![],
            start: vec!["python3.12".into(), "math/add.py".into()],
            env: vec![],
        };
        assert!(validate_candidate_languages(&py_langs, &py_files, &py_v_binding).is_ok());

        // Non-compiled JS project cannot invoke an arbitrary relative binary as start.
        let js_langs = BTreeSet::from([Language::JsTs]);
        let js_files = Files::from([("lib/add.mjs".into(), "// Prompt: p\n".into())]);
        let js_bin_binding = Binding {
            kind: "cli".into(),
            build: vec![],
            start: vec!["target/debug/demo".into()],
            env: vec![],
        };
        assert!(validate_candidate_languages(&js_langs, &js_files, &js_bin_binding).is_err());

        // Rust package literally named `node` producing `target/debug/node` is accepted!
        let rust_node_bin = Binding {
            kind: "cli".into(),
            build: vec!["cargo".into(), "build".into()],
            start: vec!["target/debug/node".into()],
            env: vec![],
        };
        assert!(validate_candidate_languages(&rust_langs, &rs_files, &rust_node_bin).is_ok());
        assert_eq!(
            native_start_artifact_path(&rust_node_bin.start, &rust_langs).unwrap(),
            Some("target/debug/node".to_owned())
        );

        // Native compiled start artifact without a build command MUST be rejected.
        let unbuilt_native = Binding {
            kind: "cli".into(),
            build: vec![],
            start: vec!["target/debug/node".into()],
            env: vec![],
        };
        let err = validate_candidate_languages(&rust_langs, &rs_files, &unbuilt_native)
            .unwrap_err()
            .to_string();
        assert!(err.contains("requires a build command"), "{err}");
    }
}
