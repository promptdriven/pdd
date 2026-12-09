//! Cargo workspace discovery and Rust `use`/`mod` production import resolution.

use super::*;

/// One Cargo package in the repository.
pub(super) struct RustCrate {
    /// Library crate name as other crates import it (hyphens as underscores).
    name: String,
    /// Repo-relative package directory (`""` for the repository root).
    root: String,
    /// Repo-relative library root file: `[lib].path`, or `src/lib.rs` by default.
    lib_file: String,
    /// `[package] name` as dependency tables name it.
    package: String,
    /// Path dependencies of every kind. Registry and git dependencies are never workspace
    /// packages, even when they share a workspace package's name.
    deps: Vec<RustPathDep>,
}

/// One `path =` dependency, given directly or inherited from `[workspace.dependencies]`.
pub(super) struct RustPathDep {
    /// Name of the dependency in code (its key, hyphens as underscores).
    code_name: String,
    /// Package name the dependency asks for.
    package: String,
    /// Whether `package =` renames it, so code names it by its key.
    renamed: bool,
    /// Repo-relative directory of the dependency package.
    dir: String,
}

impl RustCrate {
    fn in_package(&self, rel: &str) -> String {
        if self.root.is_empty() {
            normalize_posix_path(rel)
        } else {
            normalize_posix_path(&format!("{}/{rel}", self.root))
        }
    }
}

pub(super) fn read_cargo_manifest(real_root: &Path, manifest: &str) -> Option<toml::Table> {
    read_safe_utf8(real_root, manifest, DEFAULT_MAX_FILE_BYTES)?
        .parse::<toml::Table>()
        .ok()
}

/// Every `path =` entry of the `[*dependencies]` tables of the manifest in repo directory
/// `root`, also under `[target.*]`. A `workspace = true` entry takes its `path =` (relative to
/// the repository root) and `package =` rename from `[workspace.dependencies]`.
pub(super) fn manifest_deps(
    manifest: &toml::Table,
    root: &str,
    workspace_deps: Option<&toml::Table>,
) -> Vec<RustPathDep> {
    const KINDS: [&str; 3] = ["dependencies", "dev-dependencies", "build-dependencies"];
    let mut tables: Vec<&toml::Table> = KINDS
        .iter()
        .filter_map(|k| manifest.get(*k).and_then(toml::Value::as_table))
        .collect();
    if let Some(targets) = manifest.get("target").and_then(toml::Value::as_table) {
        for target in targets.values().filter_map(toml::Value::as_table) {
            tables.extend(
                KINDS
                    .iter()
                    .filter_map(|k| target.get(*k).and_then(toml::Value::as_table)),
            );
        }
    }
    let mut deps = Vec::new();
    for table in tables {
        for (key, spec) in table {
            let inherited = spec
                .get("workspace")
                .and_then(toml::Value::as_bool)
                .unwrap_or(false);
            let ws_spec = inherited
                .then(|| workspace_deps.and_then(|ws| ws.get(key)))
                .flatten();
            let renamed = spec
                .get("package")
                .or_else(|| ws_spec.and_then(|ws| ws.get("package")))
                .and_then(toml::Value::as_str);
            let (path, base) = match ws_spec {
                Some(ws) => (ws.get("path"), ""),
                None => (spec.get("path"), root),
            };
            let Some(path) = path.and_then(toml::Value::as_str) else {
                continue;
            };
            let path = path.trim().replace('\\', "/");
            if path.starts_with('/') {
                continue;
            }
            let dir = if base.is_empty() {
                normalize_posix_path(&path)
            } else {
                normalize_posix_path(&format!("{base}/{path}"))
            };
            deps.push(RustPathDep {
                code_name: key.replace('-', "_"),
                package: renamed.unwrap_or(key).to_string(),
                renamed: renamed.is_some(),
                dir,
            });
        }
    }
    deps
}

pub(super) fn manifest_crate(
    manifest: &toml::Table,
    root: &str,
    workspace_deps: Option<&toml::Table>,
) -> Option<RustCrate> {
    let lib = manifest.get("lib");
    let lib_name = lib
        .and_then(|lib| lib.get("name"))
        .and_then(toml::Value::as_str);
    let package_name = manifest
        .get("package")
        .and_then(|pkg| pkg.get("name"))
        .and_then(toml::Value::as_str);
    let lib_path = lib
        .and_then(|lib| lib.get("path"))
        .and_then(toml::Value::as_str)
        .map(|p| p.trim().replace('\\', "/"))
        .unwrap_or_else(|| "src/lib.rs".to_string());
    let name = lib_name.or(package_name)?.replace('-', "_");
    let mut krate = RustCrate {
        name,
        root: root.to_string(),
        lib_file: String::new(),
        package: package_name.unwrap_or_default().to_string(),
        deps: manifest_deps(manifest, root, workspace_deps),
    };
    krate.lib_file = krate.in_package(&lib_path);
    is_canonical_repo_path(&krate.lib_file).then_some(krate)
}

/// Matches one path segment against a Cargo workspace glob segment (`*` and `?` wildcards).
pub(super) fn glob_segment_matches(pattern: &[u8], text: &[u8]) -> bool {
    match (pattern.first(), text.first()) {
        (None, None) => true,
        (Some(b'*'), _) => {
            glob_segment_matches(&pattern[1..], text)
                || (!text.is_empty() && glob_segment_matches(pattern, &text[1..]))
        }
        (Some(b'?'), Some(_)) => glob_segment_matches(&pattern[1..], &text[1..]),
        (Some(p), Some(t)) if p == t => glob_segment_matches(&pattern[1..], &text[1..]),
        _ => false,
    }
}

pub(super) fn workspace_glob_matches(pattern: &str, dir: &str) -> bool {
    let pattern = pattern
        .trim()
        .trim_start_matches("./")
        .trim_end_matches('/');
    let pat_segs: Vec<&str> = pattern.split('/').collect();
    let dir_segs: Vec<&str> = dir.split('/').collect();
    pat_segs.len() == dir_segs.len()
        && pat_segs
            .iter()
            .zip(&dir_segs)
            .all(|(p, d)| glob_segment_matches(p.as_bytes(), d.as_bytes()))
}

/// The root package plus every `[workspace] members` package whose `Cargo.toml` is in the repo.
pub(super) fn rust_workspace_crates(
    real_root: &Path,
    repo_set: &HashSet<String>,
) -> Vec<RustCrate> {
    let Some(root_manifest) = read_cargo_manifest(real_root, "Cargo.toml") else {
        return Vec::new();
    };
    let workspace = root_manifest.get("workspace");
    let workspace_deps = workspace
        .and_then(|ws| ws.get("dependencies"))
        .and_then(toml::Value::as_table);
    let mut crates: Vec<RustCrate> = manifest_crate(&root_manifest, "", workspace_deps)
        .into_iter()
        .collect();
    let patterns = |key: &str| -> Vec<&str> {
        workspace
            .and_then(|ws| ws.get(key))
            .and_then(toml::Value::as_array)
            .map(|items| items.iter().filter_map(toml::Value::as_str).collect())
            .unwrap_or_default()
    };
    let members = patterns("members");
    let excludes = patterns("exclude");
    let mut manifests: Vec<&String> = repo_set
        .iter()
        .filter(|f| f.ends_with("/Cargo.toml"))
        .collect();
    manifests.sort();
    for manifest_path in manifests {
        let dir = posix_dirname(manifest_path);
        if members.iter().any(|m| workspace_glob_matches(m, dir))
            && !excludes.iter().any(|m| workspace_glob_matches(m, dir))
        {
            if let Some(krate) = read_cargo_manifest(real_root, manifest_path)
                .and_then(|manifest| manifest_crate(&manifest, dir, workspace_deps))
            {
                crates.push(krate);
            }
        }
    }
    crates
}

/// First production file among `{dir}/{module}.rs`, `{dir}/{module}/mod.rs` and `fallback`.
pub(super) fn rust_module_target(
    dir: &str,
    module: Option<&str>,
    fallback: Option<&str>,
    repo_set: &HashSet<String>,
) -> Option<String> {
    let prefix = if dir.is_empty() || dir == "." {
        String::new()
    } else {
        format!("{dir}/")
    };
    module
        .map(|m| vec![format!("{prefix}{m}.rs"), format!("{prefix}{m}/mod.rs")])
        .unwrap_or_default()
        .into_iter()
        .chain(fallback.map(str::to_string))
        .find(|cand| repo_set.contains(cand) && is_production_code_file(cand))
}

/// Where `crate::` paths and `mod x;` items in `file_path` resolve: the module directory and
/// root file of the library or `src/` binary target that compiles the file. `None` for files
/// outside those targets (`tests/`, `benches/`, `examples/`, `build.rs`): each such file is its
/// own crate, so `crate::` there never names the package's library.
pub(super) fn rust_target_of_file(krate: &RustCrate, file_path: &str) -> Option<(String, String)> {
    let own_crate_dirs = ["tests", "benches", "examples"].map(|d| krate.in_package(d));
    if file_path == krate.in_package("build.rs")
        || own_crate_dirs
            .iter()
            .any(|d| file_path.starts_with(&format!("{d}/")))
    {
        return None;
    }
    let lib_dir = posix_dirname(&krate.lib_file);
    let lib_dir = if lib_dir == "." { "" } else { lib_dir };
    let under = |dir: &str| dir.is_empty() || file_path.starts_with(&format!("{dir}/"));
    if under(lib_dir) && (!lib_dir.is_empty() || file_path == krate.lib_file) {
        return Some((lib_dir.to_string(), krate.lib_file.clone()));
    }
    let src_dir = krate.in_package("src");
    if under(&src_dir) {
        let main = format!("{src_dir}/main.rs");
        return Some((src_dir, main));
    }
    None
}

/// Directory that holds the child modules declared with `mod x;` inside `file_path`.
pub(super) fn rust_child_module_dir(file_path: &str, crate_root_file: &str) -> String {
    let dir = posix_dirname(file_path);
    let dir = if dir == "." { "" } else { dir };
    let file_name = file_path.rsplit('/').next().unwrap_or(file_path);
    if file_path == crate_root_file || matches!(file_name, "lib.rs" | "main.rs" | "mod.rs") {
        dir.to_string()
    } else {
        let stem = file_name.strip_suffix(".rs").unwrap_or(file_name);
        if dir.is_empty() {
            stem.to_string()
        } else {
            format!("{dir}/{stem}")
        }
    }
}

pub(in crate::formal) fn resolve_rust_production_imports(
    real_root: &Path,
    file_path: &str,
    lexed: &LexedSource,
    repo_set: &HashSet<String>,
) -> Vec<String> {
    static PATH_RE: OnceLock<Regex> = OnceLock::new();
    static BARE_RE: OnceLock<Regex> = OnceLock::new();
    static MOD_RE: OnceLock<Regex> = OnceLock::new();
    static LOCAL_MOD_RE: OnceLock<Regex> = OnceLock::new();
    let crates = rust_workspace_crates(real_root, repo_set);
    let owning_crate = crates
        .iter()
        .filter(|k| k.root.is_empty() || file_path.starts_with(&format!("{}/", k.root)))
        .max_by_key(|k| k.root.len());
    let own_target = owning_crate.and_then(|k| rust_target_of_file(k, file_path));
    let mod_re = MOD_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^\w:.])mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;").expect("re")
    });
    let local_mod_re = LOCAL_MOD_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^\w:.])mod\s+([A-Za-z_][A-Za-z0-9_]*)\s*[;{]").expect("re")
    });
    // A module declared in this file shadows any crate of the same name.
    let local_mods: HashSet<&str> = local_mod_re
        .captures_iter(&lexed.code_only)
        .map(|cap| cap.get(1).expect("name").as_str())
        .collect();
    // Workspace crates this file can name: its own package's library, and the packages its
    // manifest depends on, by the name each dependency has in code.
    let extern_crate = |name: &str| -> Option<&RustCrate> {
        let own = owning_crate?;
        if own.name == name && own.lib_file != file_path {
            return Some(own);
        }
        own.deps.iter().find_map(|dep| {
            let target = crates.iter().find(|k| {
                k.root == dep.dir && k.package.replace('-', "_") == dep.package.replace('-', "_")
            })?;
            let code_name = if dep.renamed {
                &dep.code_name
            } else {
                &target.name
            };
            (code_name == name).then_some(target)
        })
    };
    // (module directory, root file) that a crate name refers to from this file.
    let crate_named = |name: &str| -> Option<(String, String)> {
        if name == "crate" {
            return own_target.clone();
        }
        if local_mods.contains(name) {
            return None;
        }
        let krate = extern_crate(name)?;
        let lib_dir = posix_dirname(&krate.lib_file);
        let lib_dir = if lib_dir == "." { "" } else { lib_dir };
        Some((lib_dir.to_string(), krate.lib_file.clone()))
    };
    // A `krate::m` path names the file of module `m` only when the crate root declares
    // `mod m;`; any other name is an item of the root file itself.
    let mut declared: std::collections::HashMap<String, HashSet<String>> =
        std::collections::HashMap::new();
    let mut declared_module = |root_file: &str, module: &str| -> bool {
        declared
            .entry(root_file.to_string())
            .or_insert_with(|| {
                let text = if root_file == file_path {
                    Some(lexed.code_only.clone())
                } else {
                    read_safe_utf8(real_root, root_file, DEFAULT_MAX_FILE_BYTES)
                        .map(|raw| lex_c_style_source(&raw, true, false).code_only)
                };
                text.map(|code| {
                    mod_re
                        .captures_iter(&code)
                        .map(|cap| cap[1].to_string())
                        .collect()
                })
                .unwrap_or_default()
            })
            .contains(module)
    };

    let mut prod = BTreeSet::new();
    let path_re = PATH_RE.get_or_init(|| {
        Regex::new(r"(?:^|[^:\w])(?:::)?([A-Za-z_][A-Za-z0-9_]*)::([A-Za-z_][A-Za-z0-9_]*)?")
            .expect("re")
    });
    for cap in path_re.captures_iter(&lexed.code_only) {
        if let Some((dir, root_file)) = crate_named(&cap[1]) {
            let module = cap
                .get(2)
                .map(|m| m.as_str())
                .filter(|m| declared_module(&root_file, m));
            prod.extend(rust_module_target(&dir, module, Some(&root_file), repo_set));
        }
    }
    let bare_re = BARE_RE.get_or_init(|| {
        Regex::new(r"\b(?:use|extern\s+crate)\s+(?:::)?([A-Za-z_][A-Za-z0-9_]*)\s*(?:;|\bas\b)")
            .expect("re")
    });
    for cap in bare_re.captures_iter(&lexed.code_only) {
        if let Some((dir, root_file)) = crate_named(&cap[1]) {
            prod.extend(rust_module_target(&dir, None, Some(&root_file), repo_set));
        }
    }
    if let Some((_, root_file)) = &own_target {
        let child_dir = rust_child_module_dir(file_path, root_file);
        for cap in mod_re.captures_iter(&lexed.code_only) {
            prod.extend(rust_module_target(
                &child_dir,
                Some(&cap[1]),
                None,
                repo_set,
            ));
        }
    }
    prod.into_iter().collect()
}

/// Resolve explicit integration-test targets against the same workspace used
/// by Rust import analysis. A bare filter after `cargo test` is a test name,
/// not an integration-test target.
pub(in crate::formal) fn cargo_test_targets(
    root: &Path,
    args: &[String],
    repo_files: &[String],
) -> Option<Vec<String>> {
    let mut package = None;
    let mut names = Vec::new();
    let mut args = args.iter().map(String::as_str);
    while let Some(arg) = args.next() {
        match arg {
            "-p" | "--package" if package.is_none() => package = Some(args.next()?),
            "--test" => names.push(args.next()?),
            "--locked" | "--offline" | "--frozen" | "--release" | "-q" | "--quiet" => {}
            "--" => {
                if !args.all(|arg| matches!(arg, "--nocapture" | "--show-output")) {
                    return None;
                }
                break;
            }
            _ => return None,
        }
    }
    let manifest = read_cargo_manifest(root, "Cargo.toml")?;
    if package.is_none()
        && manifest
            .get("workspace")
            .and_then(|workspace| workspace.get("default-members"))
            .is_some()
    {
        return None;
    }
    let repo_set = repo_files.iter().cloned().collect();
    let workspace = rust_workspace_crates(root, &repo_set);
    let candidates: Vec<_> = workspace
        .iter()
        .filter(|krate| match package {
            Some(package) => krate.package == package,
            None => krate.root.is_empty() || !workspace.iter().any(|item| item.root.is_empty()),
        })
        .collect();
    names
        .into_iter()
        .map(|name| {
            if name.is_empty()
                || !name
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'))
            {
                return None;
            }
            let mut files = Vec::new();
            for krate in &candidates {
                let manifest = read_cargo_manifest(root, &krate.in_package("Cargo.toml"))?;
                let explicit = manifest
                    .get("test")
                    .and_then(toml::Value::as_array)
                    .and_then(|tests| {
                        tests.iter().find(|test| {
                            test.get("name").and_then(toml::Value::as_str) == Some(name)
                        })
                    });
                if let Some(path) = explicit.and_then(|test| test.get("path")) {
                    let path = path.as_str()?.strip_prefix("./").unwrap_or(path.as_str()?);
                    if !is_canonical_repo_path(path) {
                        return None;
                    }
                    let candidate = krate.in_package(path);
                    if !is_test_owned_path(&candidate) {
                        return None;
                    }
                    files.push(candidate);
                    continue;
                }
                if explicit.is_some()
                    || manifest
                        .get("package")
                        .and_then(|p| p.get("autotests"))
                        .and_then(toml::Value::as_bool)
                        != Some(false)
                {
                    for path in [format!("tests/{name}.rs"), format!("tests/{name}/main.rs")] {
                        let candidate = krate.in_package(&path);
                        if repo_set.contains(&candidate) {
                            files.push(candidate);
                        }
                    }
                }
            }
            match files.as_slice() {
                [file] => Some(file.clone()),
                _ => None,
            }
        })
        .collect()
}
