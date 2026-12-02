use pdd_infra::redact::{format_teaching_detail, scrub_child_env};
use pdd_infra::subprocess::run_direct_command;
use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

const ESLINT_CONFIG_FILES: &[&str] = &[
    "eslint.config.js",
    "eslint.config.mjs",
    "eslint.config.cjs",
    "eslint.config.ts",
    ".eslintrc",
    ".eslintrc.js",
    ".eslintrc.cjs",
    ".eslintrc.json",
    ".eslintrc.yml",
    ".eslintrc.yaml",
];

const GOLANGCI_CONFIG_FILES: &[&str] = &[
    ".golangci.yml",
    ".golangci.yaml",
    ".golangci.toml",
    ".golangci.json",
];

pub const PINNED_DESLOP_VERSION: &str = "0.1.4";
pub const DEFAULT_UPSTREAM_TIMEOUT_MS: u64 = 120_000;
const VERSION_PROBE_TIMEOUT_MS: u64 = 15_000;

fn is_executable_file(abs_path: &Path) -> bool {
    match fs::metadata(abs_path) {
        Ok(meta) => is_executable_metadata(&meta),
        Err(_) => false,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LocatedBinary {
    found: bool,
    bin: Option<PathBuf>,
    source: Option<&'static str>,
}

impl LocatedBinary {
    pub fn found(&self) -> bool {
        self.found
    }

    pub fn bin(&self) -> Option<&Path> {
        self.bin.as_deref()
    }

    pub fn source(&self) -> Option<&'static str> {
        self.source
    }
}

pub fn locate_binary(
    name: &str,
    root: &Path,
    env: &BTreeMap<String, String>,
    local_dirs: &[&str],
) -> LocatedBinary {
    for rel_dir in local_dirs {
        let candidate = root.join(rel_dir).join(name);
        if is_executable_file(&candidate) {
            return LocatedBinary {
                found: true,
                bin: Some(candidate),
                source: Some("repo-local"),
            };
        }
    }
    let path_value = env.get("PATH").map(String::as_str).unwrap_or("");
    for dir in std::env::split_paths(path_value) {
        if dir.as_os_str().is_empty() {
            continue;
        }
        let candidate = dir.join(name);
        if is_executable_file(&candidate) {
            return LocatedBinary {
                found: true,
                bin: Some(candidate),
                source: Some("PATH"),
            };
        }
    }
    LocatedBinary {
        found: false,
        bin: None,
        source: None,
    }
}

fn read_package_json(root: &Path) -> Option<Map<String, Value>> {
    let pkg_path = root.join("package.json");
    if !pkg_path.exists() {
        return None;
    }
    let Ok(raw) = fs::read_to_string(&pkg_path) else {
        return Some(Map::new());
    };
    match serde_json::from_str::<Value>(&raw) {
        Ok(Value::Object(map)) => Some(map),
        _ => Some(Map::new()),
    }
}

fn first_non_empty_line(text: &str) -> Option<String> {
    for line in text.lines() {
        let trimmed = line.trim();
        if !trimmed.is_empty() {
            return Some(trimmed.to_string());
        }
    }
    None
}

fn is_shell_boundary(b: u8) -> bool {
    b.is_ascii_whitespace() || matches!(b, b';' | b'&' | b'|' | b'(' | b')')
}

fn script_mentions_tool(scripts: &Map<String, Value>, tool_name: &str) -> bool {
    let needle = tool_name.as_bytes();
    if needle.is_empty() {
        return false;
    }
    scripts.values().any(|v| {
        let Some(s) = v.as_str() else {
            return false;
        };
        let bytes = s.as_bytes();
        let mut pos = 0usize;
        while let Some(rel) = s[pos..].find(tool_name) {
            let start = pos + rel;
            let end = start + needle.len();
            let before_ok = start == 0 || is_shell_boundary(bytes[start - 1]);
            let after_ok = end == bytes.len() || is_shell_boundary(bytes[end]);
            if before_ok && after_ok {
                return true;
            }
            pos = start + 1;
        }
        false
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpstreamLinterSpec {
    manifest: String,
    tool: String,
    bin_name: String,
    local_dirs: Vec<String>,
    args: Vec<String>,
    version_args: Vec<String>,
    display_command: String,
    pinned: Option<String>,
    configured: bool,
    optional: bool,
    install_hint: String,
}

impl UpstreamLinterSpec {
    pub fn manifest(&self) -> &str {
        &self.manifest
    }

    pub fn tool(&self) -> &str {
        &self.tool
    }

    pub fn bin_name(&self) -> &str {
        &self.bin_name
    }

    pub fn local_dirs(&self) -> &[String] {
        &self.local_dirs
    }

    pub fn args(&self) -> &[String] {
        &self.args
    }

    pub fn version_args(&self) -> &[String] {
        &self.version_args
    }

    pub fn display_command(&self) -> &str {
        &self.display_command
    }

    pub fn pinned(&self) -> Option<&str> {
        self.pinned.as_deref()
    }

    pub fn is_configured(&self) -> bool {
        self.configured
    }

    pub fn is_optional(&self) -> bool {
        self.optional
    }

    pub fn install_hint(&self) -> &str {
        &self.install_hint
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct UpstreamLinterResult {
    manifest: String,
    tool: String,
    pinned: Option<String>,
    version: Option<String>,
    command: String,
    status: String,
    exit_code: Option<i32>,
    duration_ms: u64,
    note: String,
    install_hint: Option<String>,
    stdout: String,
    stderr: String,
}

impl UpstreamLinterResult {
    pub fn manifest(&self) -> &str {
        &self.manifest
    }

    pub fn tool(&self) -> &str {
        &self.tool
    }

    pub fn pinned(&self) -> Option<&str> {
        self.pinned.as_deref()
    }

    pub fn version(&self) -> Option<&str> {
        self.version.as_deref()
    }

    pub fn command(&self) -> &str {
        &self.command
    }

    pub fn status(&self) -> &str {
        &self.status
    }

    pub fn exit_code(&self) -> Option<i32> {
        self.exit_code
    }

    pub fn duration_ms(&self) -> u64 {
        self.duration_ms
    }

    pub fn note(&self) -> &str {
        &self.note
    }

    pub fn install_hint(&self) -> Option<&str> {
        self.install_hint.as_deref()
    }

    pub fn stdout(&self) -> &str {
        &self.stdout
    }

    pub fn stderr(&self) -> &str {
        &self.stderr
    }
}

#[derive(Debug, Clone, Default)]
pub struct UpstreamLintersRun {
    ok: bool,
    results: Vec<UpstreamLinterResult>,
    errors: Vec<String>,
}

impl UpstreamLintersRun {
    pub fn ok(&self) -> bool {
        self.ok
    }

    pub fn results(&self) -> &[UpstreamLinterResult] {
        &self.results
    }

    pub fn errors(&self) -> &[String] {
        &self.errors
    }
}

pub fn detect_upstream_linters(
    root: &Path,
    env: &BTreeMap<String, String>,
) -> Vec<UpstreamLinterSpec> {
    let mut specs = Vec::new();

    if root.join("Cargo.toml").exists() {
        specs.push(UpstreamLinterSpec {
            manifest: "Cargo.toml".to_string(),
            tool: "cargo clippy".to_string(),
            bin_name: "cargo".to_string(),
            local_dirs: Vec::new(),
            args: vec![
                "clippy".to_string(),
                "--workspace".to_string(),
                "--all-targets".to_string(),
                "--".to_string(),
                "-D".to_string(),
                "warnings".to_string(),
            ],
            version_args: vec!["clippy".to_string(), "--version".to_string()],
            display_command: "cargo clippy --workspace --all-targets -- -D warnings".to_string(),
            pinned: None,
            configured: true,
            optional: false,
            install_hint: "rustup component add clippy".to_string(),
        });
        let has_allow_file = root.join(".deslop-please.allow").exists();
        specs.push(UpstreamLinterSpec {
            manifest: "Cargo.toml".to_string(),
            tool: "deslop-please".to_string(),
            bin_name: "deslop-please".to_string(),
            local_dirs: Vec::new(),
            args: if has_allow_file {
                vec!["--allow".to_string(), ".deslop-please.allow".to_string()]
            } else {
                Vec::new()
            },
            version_args: vec!["--version".to_string()],
            display_command: if has_allow_file {
                "deslop-please --allow .deslop-please.allow".to_string()
            } else {
                "deslop-please".to_string()
            },
            pinned: Some(PINNED_DESLOP_VERSION.to_string()),
            configured: true,
            optional: true,
            install_hint: format!(
                "cargo install deslop-please --version {PINNED_DESLOP_VERSION} --locked"
            ),
        });
    }

    if root.join("pyproject.toml").exists() {
        specs.push(UpstreamLinterSpec {
            manifest: "pyproject.toml".to_string(),
            tool: "ruff".to_string(),
            bin_name: "ruff".to_string(),
            local_dirs: vec![".venv/bin".to_string(), "venv/bin".to_string()],
            args: vec!["check".to_string(), ".".to_string()],
            version_args: vec!["--version".to_string()],
            display_command: "ruff check .".to_string(),
            pinned: None,
            configured: true,
            optional: false,
            install_hint: "uv tool install ruff  # or: pip install ruff".to_string(),
        });
    }

    if let Some(pkg) = read_package_json(root) {
        let mut all_deps = Map::new();
        if let Some(deps) = pkg.get("dependencies").and_then(Value::as_object) {
            for (k, v) in deps {
                all_deps.insert(k.clone(), v.clone());
            }
        }
        if let Some(dev_deps) = pkg.get("devDependencies").and_then(Value::as_object) {
            for (k, v) in dev_deps {
                all_deps.insert(k.clone(), v.clone());
            }
        }
        let empty_scripts = Map::new();
        let scripts = pkg
            .get("scripts")
            .and_then(Value::as_object)
            .unwrap_or(&empty_scripts);

        let has_oxlint_config =
            root.join(".oxlintrc.json").exists() || root.join("oxlint.json").exists();
        let has_biome_config =
            root.join("biome.json").exists() || root.join("biome.jsonc").exists();
        let has_eslint_config = ESLINT_CONFIG_FILES.iter().any(|f| root.join(f).exists());

        let has_dep = |name: &str| {
            all_deps.get(name).is_some_and(|v| match v {
                Value::Null => false,
                Value::Bool(b) => *b,
                Value::String(s) => !s.is_empty(),
                _ => true,
            })
        };

        let configured_oxlint = has_dep("oxlint")
            || has_oxlint_config
            || script_mentions_tool(scripts, "oxlint")
            || is_executable_file(&root.join("node_modules/.bin/oxlint"));
        let configured_biome = has_dep("@biomejs/biome")
            || has_biome_config
            || script_mentions_tool(scripts, "biome")
            || is_executable_file(&root.join("node_modules/.bin/biome"));
        let configured_eslint = has_dep("eslint")
            || has_eslint_config
            || script_mentions_tool(scripts, "eslint")
            || is_executable_file(&root.join("node_modules/.bin/eslint"));

        if configured_oxlint {
            let cfg_file = if root.join(".oxlintrc.json").exists() {
                Some(".oxlintrc.json")
            } else if root.join("oxlint.json").exists() {
                Some("oxlint.json")
            } else {
                None
            };
            let args = match cfg_file {
                Some(f) => vec!["-c".to_string(), f.to_string()],
                None => Vec::new(),
            };
            let display_command = match cfg_file {
                Some(f) => format!("oxlint -c {f}"),
                None => "oxlint".to_string(),
            };
            specs.push(UpstreamLinterSpec {
                manifest: "package.json".to_string(),
                tool: "oxlint".to_string(),
                bin_name: "oxlint".to_string(),
                local_dirs: vec!["node_modules/.bin".to_string()],
                args,
                version_args: vec!["--version".to_string()],
                display_command,
                pinned: all_deps
                    .get("oxlint")
                    .and_then(Value::as_str)
                    .map(String::from),
                configured: true,
                optional: false,
                install_hint: "npm install --save-dev --save-exact oxlint".to_string(),
            });
        } else if configured_biome {
            specs.push(UpstreamLinterSpec {
                manifest: "package.json".to_string(),
                tool: "biome".to_string(),
                bin_name: "biome".to_string(),
                local_dirs: vec!["node_modules/.bin".to_string()],
                args: vec!["lint".to_string(), ".".to_string()],
                version_args: vec!["--version".to_string()],
                display_command: "biome lint .".to_string(),
                pinned: all_deps
                    .get("@biomejs/biome")
                    .and_then(Value::as_str)
                    .map(String::from),
                configured: true,
                optional: false,
                install_hint: "npm install --save-dev --save-exact @biomejs/biome".to_string(),
            });
        } else if configured_eslint {
            specs.push(UpstreamLinterSpec {
                manifest: "package.json".to_string(),
                tool: "eslint".to_string(),
                bin_name: "eslint".to_string(),
                local_dirs: vec!["node_modules/.bin".to_string()],
                args: vec![".".to_string()],
                version_args: vec!["--version".to_string()],
                display_command: "eslint .".to_string(),
                pinned: all_deps
                    .get("eslint")
                    .and_then(Value::as_str)
                    .map(String::from),
                configured: true,
                optional: false,
                install_hint: "npm install --save-dev --save-exact eslint".to_string(),
            });
        } else {
            specs.push(UpstreamLinterSpec {
                manifest: "package.json".to_string(),
                tool: "oxlint".to_string(),
                bin_name: "oxlint".to_string(),
                local_dirs: vec!["node_modules/.bin".to_string()],
                args: Vec::new(),
                version_args: vec!["--version".to_string()],
                display_command: "oxlint".to_string(),
                pinned: None,
                configured: false,
                optional: true,
                install_hint: "npm install --save-dev --save-exact oxlint".to_string(),
            });
        }
    }

    if root.join("go.mod").exists() {
        let has_golangci_config = GOLANGCI_CONFIG_FILES.iter().any(|f| root.join(f).exists());
        let golangci_bin = locate_binary("golangci-lint", root, env, &[]);
        if has_golangci_config || golangci_bin.found() {
            specs.push(UpstreamLinterSpec {
                manifest: "go.mod".to_string(),
                tool: "golangci-lint".to_string(),
                bin_name: "golangci-lint".to_string(),
                local_dirs: Vec::new(),
                args: vec!["run".to_string()],
                version_args: vec!["--version".to_string()],
                display_command: "golangci-lint run".to_string(),
                pinned: None,
                configured: true,
                optional: false,
                install_hint:
                    "go install github.com/golangci/golangci-lint/cmd/golangci-lint@latest"
                        .to_string(),
            });
        } else {
            specs.push(UpstreamLinterSpec {
                manifest: "go.mod".to_string(),
                tool: "go vet".to_string(),
                bin_name: "go".to_string(),
                local_dirs: Vec::new(),
                args: vec!["vet".to_string(), "./...".to_string()],
                version_args: vec!["version".to_string()],
                display_command: "go vet ./...".to_string(),
                pinned: None,
                configured: true,
                optional: false,
                install_hint: "Install Go from https://go.dev/dl/".to_string(),
            });
        }
    }

    specs
}

pub fn run_upstream_linters(
    root: &Path,
    env: &BTreeMap<String, String>,
    timeout_ms: u64,
) -> UpstreamLintersRun {
    let specs = detect_upstream_linters(root, env);
    if specs.is_empty() {
        return UpstreamLintersRun {
            ok: true,
            results: Vec::new(),
            errors: Vec::new(),
        };
    }

    let child_env = scrub_child_env(env);
    let mut results = Vec::with_capacity(specs.len());
    let mut errors = Vec::new();

    for spec in specs {
        if !spec.configured {
            results.push(UpstreamLinterResult {
                manifest: spec.manifest,
                tool: spec.tool,
                pinned: spec.pinned,
                version: None,
                command: spec.display_command,
                status: "unconfigured".to_string(),
                exit_code: None,
                duration_ms: 0,
                note: "not run: no JS/TS linter configured in package.json (recommended: oxlint)"
                    .to_string(),
                install_hint: Some(spec.install_hint),
                stdout: String::new(),
                stderr: String::new(),
            });
            continue;
        }

        let local_refs: Vec<&str> = spec.local_dirs.iter().map(String::as_str).collect();
        let located = locate_binary(&spec.bin_name, root, env, &local_refs);
        let Some(bin_path) = located.bin().filter(|_| located.found()) else {
            results.push(UpstreamLinterResult {
                manifest: spec.manifest,
                tool: spec.tool,
                pinned: spec.pinned,
                version: None,
                command: spec.display_command,
                status: "not_installed".to_string(),
                exit_code: None,
                duration_ms: 0,
                note: "not run: not installed".to_string(),
                install_hint: Some(spec.install_hint),
                stdout: String::new(),
                stderr: String::new(),
            });
            continue;
        };
        let bin_str = bin_path.to_string_lossy();

        let ver_proc = run_direct_command(
            &bin_str,
            &spec.version_args,
            root,
            &child_env,
            VERSION_PROBE_TIMEOUT_MS,
        );
        if ver_proc.spawn_error().is_some()
            || ver_proc.timed_out()
            || (spec.tool == "cargo clippy" && ver_proc.exit_code() != Some(0))
        {
            results.push(UpstreamLinterResult {
                manifest: spec.manifest,
                tool: spec.tool,
                pinned: spec.pinned,
                version: None,
                command: spec.display_command,
                status: "not_installed".to_string(),
                exit_code: None,
                duration_ms: 0,
                note: "not run: not installed".to_string(),
                install_hint: Some(spec.install_hint),
                stdout: String::new(),
                stderr: String::new(),
            });
            continue;
        }

        let ver_text = if !ver_proc.stdout().is_empty() {
            ver_proc.stdout()
        } else {
            ver_proc.stderr()
        };
        let version = first_non_empty_line(ver_text).unwrap_or_else(|| "unknown".to_string());

        let proc = run_direct_command(&bin_str, &spec.args, root, &child_env, timeout_ms);
        let exit_code = proc.exit_code().unwrap_or(1);
        let passed = proc.ok();
        let raw_stdout = proc.stdout().to_string();
        let raw_stderr = if !proc.stderr().is_empty() {
            proc.stderr().to_string()
        } else if let Some(err) = proc.spawn_error() {
            format!("{err}\n")
        } else {
            String::new()
        };

        results.push(UpstreamLinterResult {
            manifest: spec.manifest.clone(),
            tool: spec.tool.clone(),
            pinned: spec.pinned.clone(),
            version: Some(version.clone()),
            command: spec.display_command.clone(),
            status: if passed {
                "passed".to_string()
            } else {
                "failed".to_string()
            },
            exit_code: Some(exit_code),
            duration_ms: proc.duration_ms(),
            note: if passed {
                "ok".to_string()
            } else {
                format!("exited with code {exit_code}")
            },
            install_hint: None,
            stdout: raw_stdout,
            stderr: raw_stderr,
        });

        if !passed {
            let exit_desc = match proc.signal() {
                Some(sig) => format!("signal {sig}"),
                None => format!("code {exit_code}"),
            };
            let detail = format_teaching_detail(
                &format!(
                    "Upstream linter \"{}\" ({version}) exited with {exit_desc}",
                    spec.tool
                ),
                &format!("Fix the reported issues from `{}`", spec.display_command),
                &spec.display_command,
            );
            let slug: String = spec.tool.split_whitespace().collect::<Vec<_>>().join("-");
            errors.push(format!(
                "Error: upstream linter: {}:1 [upstream-linter-failed:{slug}] {detail}",
                spec.manifest
            ));
        }
    }

    UpstreamLintersRun {
        ok: errors.is_empty(),
        results,
        errors,
    }
}

pub fn format_upstream_linter_report(results: &[UpstreamLinterResult]) -> String {
    let mut out = String::new();
    for r in results {
        if r.status == "not_installed" {
            let hint = r.install_hint.as_deref().unwrap_or("");
            out.push_str(&format!(
                "Upstream linter [{}]: {} — {} (install: {hint})\n",
                r.manifest, r.tool, r.note
            ));
            continue;
        }
        if r.status == "unconfigured" {
            let hint = r.install_hint.as_deref().unwrap_or("");
            out.push_str(&format!(
                "Upstream linter [{}]: {} — {} (recommend: {hint})\n",
                r.manifest, r.tool, r.note
            ));
            continue;
        }
        let ver = r.version.as_deref().unwrap_or("unknown");
        let pin_suffix = match r.pinned.as_deref() {
            Some(p) if !p.is_empty() => format!(", pinned {p}"),
            _ => String::new(),
        };
        let exit_str = r
            .exit_code
            .map(|c| c.to_string())
            .unwrap_or_else(|| "null".to_string());
        out.push_str(&format!(
            "Upstream linter [{}]: {} ({ver}{pin_suffix}) — exit {exit_str} ({}ms)\n",
            r.manifest, r.tool, r.duration_ms
        ));
        if !r.stdout.is_empty() {
            out.push_str(&r.stdout);
            if !r.stdout.ends_with('\n') {
                out.push('\n');
            }
        }
        if !r.stderr.is_empty() {
            out.push_str(&r.stderr);
            if !r.stderr.ends_with('\n') {
                out.push('\n');
            }
        }
    }
    out
}

fn is_executable_metadata(meta: &std::fs::Metadata) -> bool {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        meta.is_file() && (meta.permissions().mode() & 0o111) != 0
    }
    #[cfg(not(unix))]
    {
        meta.is_file()
    }
}
