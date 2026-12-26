// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::patch_store::{safe, Files};
use pdd_core::code_jit::Binding;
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

pub fn command_language(argv: &[String]) -> Option<Language> {
    let first = argv.first()?;
    let mut program = Path::new(first)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(first.as_str());
    let mut idx = 1usize;
    if matches!(program, "env" | "env.exe") {
        while let Some(arg) = argv.get(idx) {
            idx += 1;
            if arg.starts_with('-') || arg.contains('=') {
                continue;
            }
            program = Path::new(arg)
                .file_name()
                .and_then(|s| s.to_str())
                .unwrap_or(arg.as_str());
            break;
        }
    }
    let normalized = program
        .strip_suffix(".exe")
        .or_else(|| program.strip_suffix(".cmd"))
        .unwrap_or(program)
        .to_ascii_lowercase();
    match normalized.as_str() {
        "cargo" | "rustc" => Some(Language::Rust),
        "node" | "nodejs" | "npm" | "npx" | "pnpm" | "yarn" | "bun" | "deno" | "tsx" | "tsc"
        | "esbuild" | "vite" => Some(Language::JsTs),
        "python" | "python3" | "pytest" | "uv" | "poetry" | "pip" | "pip3" => {
            Some(Language::Python)
        }
        "go" => Some(Language::Go),
        "java" | "javac" | "mvn" | "gradle" => Some(Language::Java),
        "dotnet" => Some(Language::CSharp),
        "g++" | "clang++" | "c++" | "cmake" => Some(Language::Cpp),
        "swift" | "swiftc" => Some(Language::Swift),
        "kotlin" | "kotlinc" => Some(Language::Kotlin),
        _ => None,
    }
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

fn has_owner_header(path: &Path, owner: &str) -> bool {
    let Ok(mut file) = fs::File::open(path) else {
        return false;
    };
    let mut buf = [0u8; 4096];
    let Ok(n) = file.read(&mut buf) else {
        return false;
    };
    let Ok(head) = std::str::from_utf8(&buf[..n]) else {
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

fn format_languages(languages: &BTreeSet<Language>) -> String {
    languages
        .iter()
        .map(|l| l.label())
        .collect::<Vec<_>>()
        .join(", ")
}

pub fn validate_candidate_languages(
    project: &BTreeSet<Language>,
    files: &Files,
    binding: &Binding,
) -> io::Result<()> {
    if project.is_empty() {
        return Ok(());
    }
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
    for argv in [&binding.build, &binding.start] {
        if let Some(lang) = command_language(argv) {
            if !project.contains(&lang) {
                return Err(io::Error::other(format!(
                    "foreign language: candidate command uses {} in a {expected} project",
                    lang.label()
                )));
            }
        }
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
}
