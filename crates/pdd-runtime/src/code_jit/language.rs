// Prompt: prompts/cli/code-space-jit-promote.prompt.md

use super::patch_store::{safe, Files};
use pdd_core::code_jit::Binding;
use pdd_infra::path::is_canonical_repo_path;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Read},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{Mutex, OnceLock},
    time::{Duration, Instant, UNIX_EPOCH},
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

#[derive(Debug)]
pub(super) struct NormalizedCommand<'a> {
    pub raw_program: &'a str,
    pub normalized: String,
    pub args: &'a [String],
    pub has_path_sep: bool,
}

/// Single canonical command normalizer shared by language validation, package-approval
/// classification, and execution verification (P0-7, P1-6).
/// Rejects `env` with arbitrary/ambiguous flags; only bare `env [KEY=VAL...] [--] PROG ...`
/// is unwrapped identically across all checks.
pub(super) fn normalize_command_argv(argv: &[String]) -> io::Result<Option<NormalizedCommand<'_>>> {
    let Some(first) = argv.first() else {
        return Ok(None);
    };
    if first.is_empty() || first.contains('\0') {
        return Err(io::Error::other("invalid empty or NUL command token"));
    }
    let mut raw = first.as_str();
    let mut arg_start = 1usize;
    let first_has_sep = raw.contains('/') || raw.contains('\\');
    let first_base = Path::new(raw)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(raw)
        .to_ascii_lowercase();
    if matches!(first_base.as_str(), "env" | "env.exe") {
        if first_has_sep {
            return Err(io::Error::other(
                "foreign language: path-qualified env wrapper is not allowed",
            ));
        }
        let mut idx = 1usize;
        let mut found: Option<(&str, usize)> = None;
        while let Some(arg) = argv.get(idx) {
            idx += 1;
            if arg == "--" {
                if let Some(next) = argv.get(idx) {
                    found = Some((next.as_str(), idx + 1));
                }
                break;
            }
            if arg.starts_with('-') {
                return Err(io::Error::other(
                    "foreign language: env wrapper flags are not allowed",
                ));
            }
            if let Some((k, _)) = arg.split_once('=') {
                if !k.is_empty() && k.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                    continue;
                }
            }
            found = Some((arg.as_str(), idx));
            break;
        }
        let Some((wrapped, next_idx)) = found else {
            return Err(io::Error::other(
                "foreign language: env wrapper missing target command",
            ));
        };
        raw = wrapped;
        arg_start = next_idx;
    }
    let has_path_sep = raw.contains('/') || raw.contains('\\');
    let program = Path::new(raw)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(raw);
    let lower = program.to_ascii_lowercase();
    let normalized = lower
        .strip_suffix(".exe")
        .or_else(|| lower.strip_suffix(".cmd"))
        .or_else(|| lower.strip_suffix(".bat"))
        .unwrap_or(&lower)
        .to_string();
    Ok(Some(NormalizedCommand {
        raw_program: raw,
        normalized,
        args: &argv[arg_start..],
        has_path_sep,
    }))
}

/// Allowlist-based package-installation classifier using the single canonical command
/// normalizer (P0-7). For package managers, ONLY explicit safe non-install subcommands
/// without intervening value-taking flags pass without package approval; any install, add,
/// fetch, upgrade, exec/dlx, or ambiguous option-before-subcommand form requires approval.
fn is_python_installer_module(module: &str) -> bool {
    let m = module.to_ascii_lowercase();
    matches!(
        m.as_str(),
        "pip"
            | "ensurepip"
            | "easy_install"
            | "uv"
            | "poetry"
            | "pdm"
            | "hatch"
            | "flit"
            | "setuptools"
            | "pipenv"
            | "virtualenv"
            | "venv"
    ) || m.starts_with("pip.")
        || m.starts_with("uv.")
        || m.starts_with("poetry.")
        || m.starts_with("pdm.")
        || m.starts_with("hatch.")
        || m.starts_with("flit.")
        || m.starts_with("setuptools.")
        || m.starts_with("pipenv.")
}

fn python_command_requires_package_approval(args: &[String]) -> bool {
    let mut idx = 0usize;
    while let Some(arg) = args.get(idx) {
        if arg == "--" {
            return args.get(idx + 1).is_none();
        }
        if !arg.starts_with('-') || arg == "-" {
            // Reached script path argument.
            return false;
        }
        if arg == "-m" {
            let Some(module) = args.get(idx + 1) else {
                return true;
            };
            return is_python_installer_module(module);
        }
        if arg == "-W" || arg == "-X" || arg == "--check-hash-based-pycs" {
            if args.get(idx + 1).is_none() {
                return true;
            }
            idx += 2;
            continue;
        }
        if arg.starts_with("--check-hash-based-pycs=") {
            idx += 1;
            continue;
        }
        if arg.starts_with("--") {
            // Unrecognized long option -> fail closed.
            return true;
        }
        // Walk bundled short flags (e.g. `-uB`, `-mpip`, `-umpip`, `-Wignore`, `-c...`).
        let mut consumed_next = false;
        let mut saw_flag = false;
        for (byte_pos, ch) in arg[1..].char_indices() {
            saw_flag = true;
            match ch {
                'b' | 'B' | 'd' | 'E' | 'i' | 'I' | 'O' | 'P' | 'q' | 's' | 'S' | 'u' | 'v'
                | 'x' => {}
                'm' => {
                    let rest = &arg[1 + byte_pos + ch.len_utf8()..];
                    let module = if !rest.is_empty() {
                        rest
                    } else if let Some(next_mod) = args.get(idx + 1) {
                        next_mod.as_str()
                    } else {
                        return true;
                    };
                    return is_python_installer_module(module);
                }
                'W' | 'X' => {
                    let rest = &arg[1 + byte_pos + ch.len_utf8()..];
                    if rest.is_empty() {
                        if args.get(idx + 1).is_none() {
                            return true;
                        }
                        consumed_next = true;
                    }
                    break;
                }
                // Inline `-c` or any unknown short flag fails closed.
                _ => return true,
            }
        }
        if !saw_flag {
            return true;
        }
        idx += if consumed_next { 2 } else { 1 };
    }
    // No script or safe module target supplied -> fail closed.
    true
}

fn is_remote_or_pkg_specifier(arg: &str) -> bool {
    let lower = arg.to_ascii_lowercase();
    lower.starts_with("npm:")
        || lower.starts_with("jsr:")
        || lower.starts_with("http://")
        || lower.starts_with("https://")
        || lower.starts_with("data:")
}

fn deno_command_requires_package_approval(args: &[String]) -> bool {
    let Some(sub) = args.first().map(|s| s.to_ascii_lowercase()) else {
        return true;
    };
    if !matches!(sub.as_str(), "run" | "test" | "check" | "compile") {
        return true;
    }
    let mut offline = false;
    let mut idx = 1usize;
    while let Some(arg) = args.get(idx) {
        if arg == "--" {
            idx += 1;
            break;
        }
        if !arg.starts_with('-') {
            break;
        }
        let lower = arg.to_ascii_lowercase();
        if matches!(lower.as_str(), "--cached-only" | "--no-remote") {
            offline = true;
            idx += 1;
            continue;
        }
        if matches!(
            lower.as_str(),
            "-q" | "--quiet"
                | "--no-check"
                | "--frozen"
                | "--no-npm"
                | "--node-modules-dir=none"
                | "--allow-read"
                | "--allow-write"
                | "--allow-env"
                | "--allow-hrtime"
                | "--allow-sys"
                | "--no-lock"
        ) || lower.starts_with("--allow-read=")
            || lower.starts_with("--allow-write=")
            || lower.starts_with("--allow-env=")
            || lower.starts_with("--check=")
            || lower.starts_with("--lock=")
        {
            idx += 1;
            continue;
        }
        if matches!(
            lower.as_str(),
            "--config" | "-c" | "--import-map" | "--ext" | "--output" | "-o" | "--lock"
        ) {
            let Some(val) = args.get(idx + 1) else {
                return true;
            };
            if is_remote_or_pkg_specifier(val) {
                return true;
            }
            idx += 2;
            continue;
        }
        if let Some((flag, val)) = lower.split_once('=') {
            if matches!(flag, "--config" | "--import-map" | "--ext" | "--output")
                && !is_remote_or_pkg_specifier(val)
            {
                idx += 1;
                continue;
            }
        }
        // Any network, reload, preload, or unknown Deno flag fails closed.
        return true;
    }
    let Some(target) = args.get(idx) else {
        return true;
    };
    if is_remote_or_pkg_specifier(target) {
        return true;
    }
    !offline
}

fn uv_command_requires_package_approval(args: &[String]) -> bool {
    if !args.first().is_some_and(|a| a.eq_ignore_ascii_case("run")) {
        return true;
    }
    let mut offline_or_no_sync = false;
    let mut idx = 1usize;
    while let Some(arg) = args.get(idx) {
        if arg == "--" {
            idx += 1;
            break;
        }
        if !arg.starts_with('-') {
            // First positional command/script reached; trailing flags belong to the launched
            // program, NOT to `uv run` (P0-6).
            break;
        }
        let lower = arg.to_ascii_lowercase();
        if matches!(lower.as_str(), "--offline" | "--no-sync") {
            offline_or_no_sync = true;
            idx += 1;
            continue;
        }
        if matches!(
            lower.as_str(),
            "-q" | "--quiet"
                | "-v"
                | "--verbose"
                | "--frozen"
                | "--locked"
                | "--no-dev"
                | "--no-project"
                | "--isolated"
        ) {
            idx += 1;
            continue;
        }
        if matches!(
            lower.as_str(),
            "--directory" | "--project" | "-p" | "--python"
        ) {
            if args.get(idx + 1).is_none() {
                return true;
            }
            idx += 2;
            continue;
        }
        if lower.starts_with("--directory=")
            || lower.starts_with("--project=")
            || lower.starts_with("--python=")
        {
            idx += 1;
            continue;
        }
        // Any `--with`, `--with-requirements`, `--from`, index flag, or unknown flag fails closed.
        return true;
    }
    if args.get(idx).is_none() {
        return true;
    }
    !offline_or_no_sync
}

fn maven_or_gradle_requires_package_approval(args: &[String]) -> bool {
    if args.is_empty() {
        return true;
    }
    let mut offline = false;
    for arg in args {
        let l = arg.to_ascii_lowercase();
        if l == "-o" || l == "--offline" {
            offline = true;
            continue;
        }
        if l.contains("install-file")
            || l.contains("dependency:get")
            || l.contains("dependency:resolve")
            || l == "-u"
            || l == "--update-snapshots"
            || l == "--refresh-dependencies"
            || l == "wrapper"
        {
            return true;
        }
    }
    !offline
}

pub(crate) fn is_package_install_command(argv: &[String]) -> bool {
    let Ok(Some(cmd)) = normalize_command_argv(argv) else {
        return !argv.is_empty();
    };
    let prog = cmd.normalized.as_str();
    let args = cmd.args;

    // Standalone installers / package-downloading launchers always require package approval.
    if matches!(
        prog,
        "pip"
            | "pip3"
            | "pipx"
            | "easy_install"
            | "conda"
            | "mamba"
            | "brew"
            | "apt"
            | "apt-get"
            | "apk"
            | "yum"
            | "dnf"
            | "pacman"
            | "choco"
            | "winget"
            | "npx"
            | "pnpx"
            | "bunx"
            | "gem"
            | "bundler"
            | "bundle"
            | "composer"
    ) || matches_versioned(prog, "pip")
    {
        return true;
    }

    if prog == "python"
        || prog == "python3"
        || prog == "pypy"
        || prog == "pypy3"
        || matches_versioned(prog, "python")
        || matches_versioned(prog, "pypy")
    {
        return python_command_requires_package_approval(args);
    }

    if prog == "deno" {
        return deno_command_requires_package_approval(args);
    }

    if prog == "uv" {
        return uv_command_requires_package_approval(args);
    }

    // JS/TS package managers: ONLY explicit safe non-install first-arg subcommands are allowed
    // without package approval (blocks `--prefix /tmp install`, `-C dir add`, `dlx`, `exec`, `x`, etc.).
    if matches!(prog, "npm" | "pnpm" | "yarn" | "bun") {
        let Some(sub) = args.first().map(|s| s.to_ascii_lowercase()) else {
            return true;
        };
        return !matches!(
            sub.as_str(),
            "run" | "test" | "build" | "start" | "lint" | "typecheck" | "check"
        );
    }

    // Cargo: ONLY explicit safe build/check subcommands (optionally preceded by pure boolean flags).
    if prog == "cargo" {
        let mut idx = 0usize;
        while let Some(arg) = args.get(idx) {
            if matches!(
                arg.as_str(),
                "--offline" | "--locked" | "--frozen" | "--quiet" | "-q" | "--verbose" | "-v"
            ) {
                idx += 1;
                continue;
            }
            break;
        }
        let Some(sub) = args.get(idx).map(|s| s.to_ascii_lowercase()) else {
            return true;
        };
        return !matches!(
            sub.as_str(),
            "build" | "check" | "test" | "run" | "clippy" | "fmt" | "doc" | "bench"
        );
    }

    // Go: ONLY safe build/test/vet/run/fmt subcommands as the immediate first arg.
    if prog == "go" || matches_versioned(prog, "go") {
        let Some(sub) = args.first().map(|s| s.to_ascii_lowercase()) else {
            return true;
        };
        return !matches!(sub.as_str(), "build" | "test" | "vet" | "run" | "fmt");
    }

    // poetry: any install/add/update/sync requires approval; only `poetry check` is safe.
    if prog == "poetry" {
        return !args
            .first()
            .is_some_and(|a| a.eq_ignore_ascii_case("check"));
    }

    // dotnet: ONLY safe build/test/run subcommands as immediate first arg (`add`/`restore`/`tool`/`nuget` require approval).
    if prog == "dotnet" || matches_versioned(prog, "dotnet") {
        let Some(sub) = args.first().map(|s| s.to_ascii_lowercase()) else {
            return true;
        };
        return !matches!(sub.as_str(), "build" | "test" | "run");
    }

    // Swift: ONLY `swift build` / `swift test` / `swift run`.
    if prog == "swift" || matches_versioned(prog, "swift") {
        let Some(sub) = args.first().map(|s| s.to_ascii_lowercase()) else {
            return true;
        };
        return !matches!(sub.as_str(), "build" | "test" | "run");
    }

    // Maven / Gradle: require offline mode and reject dependency-fetch goals.
    if matches!(prog, "mvn" | "mvnw" | "gradle" | "gradlew") {
        return maven_or_gradle_requires_package_approval(args);
    }

    false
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
    let cmd = normalize_command_argv(argv).ok()??;
    if cmd.has_path_sep {
        return None;
    }
    let normalized = cmd.normalized;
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
    let Some(cmd) = normalize_command_argv(argv)? else {
        return Ok(false);
    };
    let raw = cmd.raw_program;
    let normalized = cmd.normalized;
    let expected = if project.is_empty() {
        "supported".to_string()
    } else {
        format_languages(project)
    };
    // Path-qualified executables (`./python3`, `bin/node`, `target/debug/app`, `/tmp/foo`)
    // are NEVER classified as trusted system runtimes by basename (P1-6). They are allowed
    // ONLY as freshly compiled native start artifacts produced by `binding.build`.
    if cmd.has_path_sep {
        if !is_build && is_build_output_dir_artifact(raw, project) {
            return Ok(true);
        }
        if !is_build && is_project_compiled_artifact(raw, &normalized, project) {
            return Ok(true);
        }
        return Err(io::Error::other(format!(
            "foreign language: path-qualified command ({raw}) is not an allowlisted runtime or built native artifact in a {expected} project"
        )));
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
    Err(io::Error::other(format!(
        "foreign language: unsupported command ({normalized}) in a {expected} project"
    )))
}

/// If `argv` launches a project-relative compiled native artifact (rather than an
/// allowlisted interpreter or runtime), returns its normalized relative path inside
/// the workspace so `verify` can prove the build command produced it freshly as a
/// real native binary (ELF/Mach-O/PE).
pub(super) fn native_start_artifact_path(
    argv: &[String],
    project: &BTreeSet<Language>,
) -> io::Result<Option<String>> {
    let Some(cmd) = normalize_command_argv(argv)? else {
        return Ok(None);
    };
    if !validate_command_argv(argv, false, project)? {
        return Ok(None);
    }
    let normalized = cmd.raw_program.replace('\\', "/");
    let stripped = normalized.trim_start_matches("./");
    Ok(Some(stripped.to_owned()))
}

/// Validate both `binding.build` and `binding.start` against the exact same language and
/// command allowlist policy across generation, cache reuse, and committed-code local
/// verification (P1-7).
pub fn validate_binding_languages(
    project: &BTreeSet<Language>,
    binding: &Binding,
) -> io::Result<()> {
    validate_command_argv(&binding.build, true, project)?;
    let start_is_native = validate_command_argv(&binding.start, false, project)?;
    if start_is_native && binding.build.is_empty() {
        return Err(io::Error::other(
            "native start artifact requires a build command",
        ));
    }
    Ok(())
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
    validate_binding_languages(project, binding)
}

fn stat_token(path: &Path) -> Option<(PathBuf, u64, u128)> {
    let canon = fs::canonicalize(path).ok()?;
    let meta = fs::metadata(&canon).ok()?;
    if !meta.is_file() {
        return None;
    }
    let mtime_nanos = meta
        .modified()
        .ok()
        .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    Some((canon, meta.len(), mtime_nanos))
}

fn probe_tool_version_line(exe: &Path, tool_name: &str) -> String {
    type VersionCacheMap = BTreeMap<(PathBuf, u64, u128), String>;
    static CACHE: OnceLock<Mutex<VersionCacheMap>> = OnceLock::new();
    let Some(key) = stat_token(exe) else {
        return format!("{tool_name}:missing");
    };
    let cache = CACHE.get_or_init(|| Mutex::new(BTreeMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(cached) = guard.get(&key) {
            return cached.clone();
        }
    }
    let version_arg = if tool_name == "go" || matches_versioned(tool_name, "go") {
        "version"
    } else if tool_name == "java" || matches_versioned(tool_name, "java") {
        "-version"
    } else {
        "--version"
    };
    let mut cmd = Command::new(&key.0);
    cmd.arg(version_arg)
        .env_clear()
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if let Some(sysroot) = std::env::var_os("SYSTEMROOT") {
        cmd.env("SYSTEMROOT", sysroot);
    }
    if let Some(parent) = key.0.parent() {
        cmd.env("PATH", parent);
    }
    let mut line = String::new();
    if let Ok(mut child) = cmd.spawn() {
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            match child.try_wait() {
                Ok(Some(_)) => {
                    let mut out = String::new();
                    if let Some(s) = child.stdout.take() {
                        let _ = s.take(4096).read_to_string(&mut out);
                    }
                    if out.trim().is_empty() {
                        if let Some(s) = child.stderr.take() {
                            let _ = s.take(4096).read_to_string(&mut out);
                        }
                    }
                    line = out.lines().next().unwrap_or("").trim().to_owned();
                    break;
                }
                Ok(None) if Instant::now() >= deadline => {
                    let _ = child.kill();
                    let _ = child.wait();
                    break;
                }
                Ok(None) => std::thread::sleep(Duration::from_millis(10)),
                Err(_) => break,
            }
        }
    }
    let identity = format!("{}:{}:{}:{}", key.0.to_string_lossy(), key.1, key.2, line);
    if let Ok(mut guard) = cache.lock() {
        guard.insert(key, identity.clone());
    }
    identity
}

fn find_safe_tool_in_path(tool: &str, repo_root: &Path) -> Option<PathBuf> {
    if tool.is_empty() || tool.contains('/') || tool.contains('\\') {
        return None;
    }
    let root_c = fs::canonicalize(repo_root).unwrap_or_else(|_| repo_root.to_path_buf());
    let path_var = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path_var) {
        if !dir.is_absolute() {
            continue;
        }
        let dir_c = fs::canonicalize(&dir).unwrap_or(dir);
        if dir_c == root_c || dir_c.starts_with(&root_c) {
            continue;
        }
        let cand = dir_c.join(tool);
        if cand.is_file() {
            return Some(cand);
        }
        #[cfg(windows)]
        {
            for ext in ["exe", "cmd", "bat"] {
                let with_ext = dir_c.join(format!("{tool}.{ext}"));
                if with_ext.is_file() {
                    return Some(with_ext);
                }
            }
        }
    }
    None
}

/// Stable fingerprint of the active verification engine (`pdd` binary + runtime client /
/// interpreter endpoint) AND resolved compiler/interpreter executables & versions for the
/// project's languages and binding commands (P1-9).
pub fn verification_toolchain_fingerprint(
    root: &Path,
    langs: &BTreeSet<Language>,
    binding: Option<&Binding>,
    pdd_bin: Option<&Path>,
) -> String {
    let mut tool_names: BTreeSet<String> = BTreeSet::new();
    for lang in langs {
        match lang {
            Language::Rust => {
                tool_names.insert("cargo".into());
                tool_names.insert("rustc".into());
            }
            Language::JsTs => {
                tool_names.insert("node".into());
            }
            Language::Python => {
                tool_names.insert("python3".into());
            }
            Language::Go => {
                tool_names.insert("go".into());
            }
            Language::Java => {
                tool_names.insert("java".into());
                tool_names.insert("javac".into());
            }
            Language::CSharp => {
                tool_names.insert("dotnet".into());
            }
            Language::Cpp => {
                tool_names.insert("c++".into());
            }
            Language::Swift => {
                tool_names.insert("swift".into());
            }
            Language::Kotlin => {
                tool_names.insert("kotlinc".into());
            }
        }
    }
    if let Some(b) = binding {
        for argv in [&b.build, &b.start] {
            if let Ok(Some(cmd)) = normalize_command_argv(argv) {
                if !cmd.has_path_sep {
                    tool_names.insert(cmd.normalized);
                }
            }
        }
    }
    let mut resolved_tools = BTreeMap::new();
    for tool in tool_names {
        let entry = find_safe_tool_in_path(&tool, root)
            .map(|p| probe_tool_version_line(&p, &tool))
            .unwrap_or_else(|| "missing".into());
        resolved_tools.insert(tool, entry);
    }
    let pdd_id = pdd_bin
        .and_then(stat_token)
        .map(|(p, len, mt)| format!("{}:{}:{}", p.to_string_lossy(), len, mt));
    let core_id = pdd_core::code_jit::jit_binding_toolchain_identity(root, binding);
    super::cache::hash(serde_json::to_vec(&(core_id, pdd_id, resolved_tools)).unwrap_or_default())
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

        // P1-6: Path-qualified `./python3` in a Python project MUST be rejected (not trusted as system python3).
        let py_langs = BTreeSet::from([Language::Python]);
        let py_files = Files::from([(
            "add.py".into(),
            "# Prompt: p
"
            .into(),
        )]);
        let local_py = Binding {
            kind: "cli".into(),
            build: vec![],
            start: vec!["./python3".into(), "add.py".into()],
            env: vec![],
        };
        assert!(validate_candidate_languages(&py_langs, &py_files, &local_py).is_err());

        // P0-7: Flag-before-subcommand package installs are caught by allowlist classifier.
        assert!(is_package_install_command(&[
            "npm".into(),
            "--prefix".into(),
            "/tmp".into(),
            "install".into(),
            "left-pad".into()
        ]));
        assert!(is_package_install_command(&[
            "pip".into(),
            "--cache-dir".into(),
            "/tmp".into(),
            "install".into(),
            "requests".into()
        ]));
        assert!(is_package_install_command(&[
            "cargo".into(),
            "--manifest-path".into(),
            "Cargo.toml".into(),
            "install".into(),
            "ripgrep".into()
        ]));
        assert!(is_package_install_command(&[
            "python3".into(),
            "-u".into(),
            "-m".into(),
            "pip".into(),
            "install".into(),
            "requests".into()
        ]));
        assert!(!is_package_install_command(&[
            "cargo".into(),
            "build".into(),
            "--bin".into(),
            "add".into()
        ]));
        assert!(!is_package_install_command(&[
            "cargo".into(),
            "--offline".into(),
            "build".into()
        ]));
        assert!(!is_package_install_command(&[
            "npm".into(),
            "run".into(),
            "build".into()
        ]));
    }

    #[test]
    fn package_approval_enforces_fail_closed_grammars_for_python_deno_uv_and_mvn() {
        // Attached/bundled Python `-m` forms and inline `-c` must require package approval.
        assert!(is_package_install_command(&[
            "python3".into(),
            "-mpip".into(),
            "install".into(),
            "x".into()
        ]));
        assert!(is_package_install_command(&[
            "python3".into(),
            "-umpip".into(),
            "install".into(),
            "x".into()
        ]));
        assert!(is_package_install_command(&[
            "python3".into(),
            "-Bum".into(),
            "pip".into(),
            "install".into(),
            "x".into()
        ]));
        assert!(is_package_install_command(&[
            "python3".into(),
            "-m".into(),
            "pip.main".into()
        ]));
        assert!(is_package_install_command(&[
            "python3".into(),
            "-c".into(),
            "import pip".into()
        ]));
        assert!(!is_package_install_command(&[
            "python3".into(),
            "-u".into(),
            "app.py".into()
        ]));
        assert!(!is_package_install_command(&[
            "python3".into(),
            "-u".into(),
            "-m".into(),
            "unittest".into()
        ]));

        // Deno requires explicit offline flags before target and rejects remote/pkg specifiers.
        assert!(is_package_install_command(&[
            "deno".into(),
            "install".into(),
            "jsr:@std/path".into()
        ]));
        assert!(is_package_install_command(&[
            "deno".into(),
            "add".into(),
            "npm:lodash".into()
        ]));
        assert!(is_package_install_command(&[
            "deno".into(),
            "run".into(),
            "app.ts".into()
        ]));
        assert!(is_package_install_command(&[
            "deno".into(),
            "run".into(),
            "--cached-only".into(),
            "npm:evil".into()
        ]));
        assert!(is_package_install_command(&[
            "deno".into(),
            "run".into(),
            "app.ts".into(),
            "--cached-only".into()
        ]));
        assert!(!is_package_install_command(&[
            "deno".into(),
            "run".into(),
            "--cached-only".into(),
            "app.ts".into()
        ]));
        assert!(!is_package_install_command(&[
            "deno".into(),
            "run".into(),
            "--no-remote".into(),
            "app.ts".into()
        ]));

        // `uv run` only honors `--offline`/`--no-sync` among its own flags BEFORE target, never after!
        assert!(is_package_install_command(&[
            "uv".into(),
            "run".into(),
            "app.py".into(),
            "--offline".into()
        ]));
        assert!(is_package_install_command(&[
            "uv".into(),
            "run".into(),
            "--".into(),
            "app.py".into(),
            "--no-sync".into()
        ]));
        assert!(is_package_install_command(&[
            "uv".into(),
            "run".into(),
            "--offline".into(),
            "--with".into(),
            "requests".into(),
            "app.py".into()
        ]));
        assert!(!is_package_install_command(&[
            "uv".into(),
            "run".into(),
            "--offline".into(),
            "app.py".into()
        ]));
        assert!(!is_package_install_command(&[
            "uv".into(),
            "run".into(),
            "--no-sync".into(),
            "python3".into(),
            "app.py".into()
        ]));

        // Maven/Gradle require offline flag.
        assert!(is_package_install_command(&[
            "mvn".into(),
            "package".into()
        ]));
        assert!(!is_package_install_command(&[
            "mvn".into(),
            "-o".into(),
            "package".into()
        ]));
    }
}
