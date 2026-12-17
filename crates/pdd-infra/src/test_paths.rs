// Prompt: prompts/cli/test-selection.prompt.md

//! Single source of truth for test-directory and test-file path classification
//! across Core, Lint, and Prove (matching `src/shared/test-paths.mjs` in `pdd@0.1.54`,
//! plus the C1 exemption for production Rust modules under `src/`).

use crate::fs_safe::{read_regular_bytes, ReadStatus};
use crate::git::git_exec;
use crate::path::normalize_posix_path;
use regex::Regex;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fs;
use std::path::Path;
use std::sync::OnceLock;

pub const TEST_DIR_NAMES: &[&str] = &["test", "tests", "__tests__", "tests_py"];
pub const TEST_DIR_WITH_SPEC_NAMES: &[&str] = &["test", "tests", "__tests__", "tests_py", "spec"];
pub const NON_SCENARIO_TEST_DIRS: &[&str] = &[
    "fixtures",
    "__fixtures__",
    "mocks",
    "__mocks__",
    "snapshots",
    "__snapshots__",
    "data",
    "testdata",
    "golden",
    "cassettes",
];
pub const DEFAULT_SCENARIO_SNIFF_BYTES: usize = 256 * 1024;

const DEV_TOOL_KEYS: &[&str] = &[
    "ruff", "mypy", "coverage", "flake8", "black", "isort", "pylint", "pyright", "ty",
];

fn test_dir_name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(?:tests?(?:[_-][a-z0-9]+)?|__tests__)$").expect("re"))
}

fn test_dir_segment_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:tests?(?:[_-][a-z0-9]+)?|__tests__)/").expect("re")
    })
}

fn test_filename_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:^|/)(?:[^/]+\.(?:test|spec)\.[^/]+|test_[^/]+\.[^/]+|[^/]+_test\.[^/]+)$",
        )
        .expect("re")
    })
}

fn test_prompt_prefix_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:^|/)prompts/(?:tests?(?:[_-][a-z0-9]+)?|__tests__)/|/(?:[^/]+\.(?:test|spec)\.prompt\.md)$|^(?:[^/]+\.(?:test|spec)\.prompt\.md)$",
        )
        .expect("re")
    })
}

fn test_fixtures_subdir_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)(?:^|/)(?:tests?(?:[_-][a-z0-9]+)?|__tests__)/fixtures/").expect("re")
    })
}

fn test_scenario_json_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)(?:tests?|__tests__)/.*\.json$").expect("re"))
}

fn root_test_scenario_json_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)^(?:tests?|__tests__)/.*\.json$").expect("re"))
}

fn colocated_test_path_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:\.(?:test|spec)\.(?:[cm]?[jt]s|[jt]sx)|(?:^|/)test_[^/]+\.py$|_test\.(?:py|go|rs)$|^(?:tests?(?:[_-][a-z0-9]+)?|__tests__|fixtures)/)",
        )
        .expect("re")
    })
}

fn test_target_file_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)(?:\.(?:test|spec)\.[a-z0-9]+$|_test\.(?:py|go|rs)$|(?:^|/)test_[^/]+\.py$)",
        )
        .expect("re")
    })
}

fn top_helper_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(r"(?i)^(?:fixtures|helpers|harbor|conftest|[^/]*harness)(?:/|$)").expect("re")
    })
}

fn js_ext_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\.(?:[cm]?[jt]s|[jt]sx)$").expect("re"))
}

fn js_test_dot_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"\.(?:test|spec)\.").expect("re"))
}

fn is_test_dir_segment(seg: &str) -> bool {
    test_dir_name_re().is_match(seg)
}

fn has_test_dir_segment(path: &str) -> bool {
    path.split('/').any(is_test_dir_segment)
}

/// C1 exemption: production Rust modules under `src/` (e.g. `src/compiled_test.rs`,
/// `crates/pdd-runtime/src/compiled_test.rs`, `src/gates/test_env.rs`,
/// `crates/pdd-infra/src/test_paths.rs`) follow snake_case naming and are
/// production modules, not standalone test suites (which live in `tests/` or use `.test.rs`).
fn is_production_rust_src_module(path: &str) -> bool {
    if !crate::path::ends_with_ascii_ci(path, ".rs") {
        return false;
    }
    let parts: Vec<&str> = path.split('/').collect();
    if parts.len() < 2 {
        return false;
    }
    let dirs = &parts[..parts.len() - 1];
    let base = parts[parts.len() - 1];
    let lower_base = base.to_ascii_lowercase();
    if lower_base.contains(".test.") || lower_base.contains(".spec.") {
        return false;
    }
    if dirs
        .iter()
        .any(|d| is_test_dir_segment(d) || d.eq_ignore_ascii_case("spec"))
    {
        return false;
    }
    dirs.contains(&"src")
}

pub fn is_test_owned_path_match(path: &str) -> bool {
    if is_production_rust_src_module(path) {
        return false;
    }
    test_dir_segment_re().is_match(path) || test_filename_re().is_match(path)
}

pub fn is_test_prompt_path_match(path: &str) -> bool {
    test_prompt_prefix_re().is_match(path)
        || (test_dir_segment_re().is_match(path) && !test_fixtures_subdir_re().is_match(path))
}

pub fn is_test_scenario_json_path(path: &str) -> bool {
    test_scenario_json_re().is_match(path)
}

pub fn is_root_test_scenario_json_path(path: &str) -> bool {
    root_test_scenario_json_re().is_match(path)
}

pub fn is_colocated_test_path(path: &str) -> bool {
    colocated_test_path_re().is_match(path)
}

pub fn is_test_target_file(path: &str) -> bool {
    test_target_file_re().is_match(path)
}

fn non_scenario_json_name_re() -> &'static Regex {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| {
        Regex::new(
            r"(?i)^(?:\..+|cases|.*[-.]cases|app-map|.*\.app-map|pdd|tsconfig(?:\.[^/]+)?|jsconfig|package(?:-lock)?|npm-shrinkwrap|composer|biome|deno|jsr|eslint|prettier|vitest|jest|babel|firebase|firestore\.indexes|vercel|netlify|wrangler)\.json$",
        )
        .expect("re")
    })
}

fn is_non_scenario_json_name(base: &str) -> bool {
    non_scenario_json_name_re().is_match(base)
}

pub fn is_candidate_scenario_json_path(rel_path: &str, allow_dunder_tests: bool) -> bool {
    if !crate::path::ends_with_ascii_ci(rel_path, ".json") {
        return false;
    }
    let normalized = rel_path.replace('\\', "/");
    if normalized.starts_with(".pdd/records/") {
        return false;
    }
    let parts: Vec<&str> = normalized.split('/').collect();
    let base = parts.last().copied().unwrap_or("");
    let dirs = if parts.len() > 1 {
        &parts[..parts.len() - 1]
    } else {
        &[][..]
    };
    let mut last_test_dir: Option<usize> = None;
    for (idx, dir) in dirs.iter().enumerate().rev() {
        if dir.eq_ignore_ascii_case("test")
            || dir.eq_ignore_ascii_case("tests")
            || (allow_dunder_tests && dir.eq_ignore_ascii_case("__tests__"))
        {
            last_test_dir = Some(idx);
            break;
        }
    }
    let Some(test_idx) = last_test_dir else {
        return false;
    };
    if dirs[test_idx + 1..].iter().any(|part| {
        let lower = part.to_ascii_lowercase();
        NON_SCENARIO_TEST_DIRS.contains(&lower.as_str())
    }) {
        return false;
    }
    !is_non_scenario_json_name(base)
}

pub fn is_pdd_scenario_document(doc: &Value) -> bool {
    let Some(obj) = doc.as_object() else {
        return false;
    };
    let sv = obj
        .get("schema_version")
        .and_then(Value::as_str)
        .map(str::trim)
        .unwrap_or("");
    if obj.get("cases").is_some_and(Value::is_array)
        || sv.starts_with("pdd.native-cases.")
        || sv.starts_with("prompt-runtime.app-map.")
    {
        return false;
    }
    if sv.starts_with("prompt-runtime.program-scenario.") || sv.starts_with("pdd.scenario.") {
        return true;
    }
    if !sv.is_empty() {
        return false;
    }
    if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
        if obj.get("story_path").is_some_and(Value::is_string)
            || obj.get("criteria").is_some_and(Value::is_array)
            || obj.get("initial_world").is_some_and(Value::is_object)
            || obj.get("entry_path").is_some_and(Value::is_string)
            || obj.get("entry_paths").is_some_and(Value::is_array)
            || obj.get("seeds").is_some_and(Value::is_object)
            || obj.get("simulation").is_some_and(Value::is_object)
            || obj.get("app_maps").is_some_and(Value::is_array)
        {
            return true;
        }
        if steps.iter().take(5).any(|step| {
            step.as_object().is_some_and(|so| {
                so.get("step_id").is_some_and(Value::is_string)
                    || so.get("entry_path").is_some_and(Value::is_string)
                    || so.get("operation").is_some_and(Value::is_string)
                    || so.contains_key("checks")
            })
        }) {
            return true;
        }
    }
    obj.get("story_path")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty())
}

pub fn looks_like_pdd_scenario_text(text: &str) -> bool {
    if text.trim().is_empty() {
        return false;
    }
    if let Ok(doc) = serde_json::from_str::<Value>(text) {
        return is_pdd_scenario_document(&doc);
    }
    static NON_SCENARIO_SV_RE: OnceLock<Regex> = OnceLock::new();
    static CASES_RE: OnceLock<Regex> = OnceLock::new();
    static SCENARIO_SV_RE: OnceLock<Regex> = OnceLock::new();
    static STORY_PATH_RE: OnceLock<Regex> = OnceLock::new();
    static ANY_SV_RE: OnceLock<Regex> = OnceLock::new();

    let non_scen_sv = NON_SCENARIO_SV_RE.get_or_init(|| {
        Regex::new(
            r#"(?i)"schema_version"\s*:\s*"(?:pdd\.native-cases\.|prompt-runtime\.app-map\.)"#,
        )
        .expect("re")
    });
    if non_scen_sv.is_match(text) {
        return false;
    }
    let cases_re = CASES_RE.get_or_init(|| Regex::new(r#""cases"\s*:\s*\["#).expect("re"));
    if cases_re.is_match(text) {
        return false;
    }
    let scen_sv = SCENARIO_SV_RE.get_or_init(|| {
        Regex::new(
            r#"(?i)"schema_version"\s*:\s*"(?:prompt-runtime\.program-scenario\.|pdd\.scenario\.)"#,
        )
        .expect("re")
    });
    if scen_sv.is_match(text) {
        return true;
    }
    let story_re =
        STORY_PATH_RE.get_or_init(|| Regex::new(r#""story_path"\s*:\s*"[^"]+""#).expect("re"));
    if !story_re.is_match(text) {
        return false;
    }
    let any_sv = ANY_SV_RE
        .get_or_init(|| Regex::new(r#"(?i)"schema_version"\s*:\s*"([^"]*)""#).expect("re"));
    for cap in any_sv.captures_iter(text) {
        let sv = cap
            .get(1)
            .map(|m| m.as_str())
            .unwrap_or("")
            .to_ascii_lowercase();
        if !sv.starts_with("prompt-runtime.program-scenario.") && !sv.starts_with("pdd.scenario.") {
            return false;
        }
    }
    true
}

pub fn is_pdd_scenario_json_file(root: &Path, rel_path: &str, max_bytes: usize) -> bool {
    if rel_path.is_empty() {
        return false;
    }
    let normalized = rel_path.replace('\\', "/");
    let trimmed = normalized.strip_prefix("./").unwrap_or(&normalized);
    let cap = if max_bytes == 0 {
        DEFAULT_SCENARIO_SNIFF_BYTES
    } else {
        max_bytes
    };
    match read_regular_bytes(root, trimmed, cap, true) {
        ReadStatus::Ok(bytes) => {
            let text = String::from_utf8_lossy(&bytes);
            looks_like_pdd_scenario_text(&text)
        }
        _ => false,
    }
}

pub fn is_js_test_path(path: &str) -> bool {
    if path.is_empty() {
        return false;
    }
    let parts: Vec<&str> = path.split('/').collect();
    let base = parts.last().copied().unwrap_or("");
    js_ext_re().is_match(base)
        && (js_test_dot_re().is_match(base) || parts.iter().any(|p| is_test_dir_segment(p)))
}

fn norm_dir(raw: &str) -> Option<String> {
    let replaced = raw.trim().replace('\\', "/");
    let stripped = replaced
        .strip_prefix("./")
        .unwrap_or(&replaced)
        .trim_end_matches('/');
    if stripped.is_empty()
        || stripped.starts_with('/')
        || stripped.split('/').any(|seg| seg == "..")
    {
        None
    } else {
        Some(stripped.to_string())
    }
}

fn read_config_text(root: &Path, rel: &str, git_ref: Option<&str>) -> Option<String> {
    if let Some(gref) = git_ref {
        let spec = format!("{gref}:{rel}");
        let res = git_exec(root, &["show", &spec]);
        if res.ok() {
            Some(res.stdout_utf8())
        } else {
            None
        }
    } else {
        fs::read_to_string(root.join(rel)).ok()
    }
}

fn strip_ini_inline_comment(val: &str) -> &str {
    let bytes = val.as_bytes();
    for i in 0..bytes.len() {
        if (bytes[i] == b'#' || bytes[i] == b';') && i > 0 && bytes[i - 1].is_ascii_whitespace() {
            return val[..i].trim();
        }
    }
    val.trim()
}

fn parse_ini_section(text: &str, allowed_sections: &[&str]) -> BTreeMap<String, String> {
    let allowed: HashSet<&str> = allowed_sections.iter().copied().collect();
    let mut entries: BTreeMap<String, String> = BTreeMap::new();
    let mut section = String::new();
    let mut active_key: Option<String> = None;

    for raw_line in text.split('\n') {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let trimmed_start = line.trim_start();
        let stripped = if trimmed_start.starts_with('#') || trimmed_start.starts_with(';') {
            ""
        } else {
            line
        };
        let t = stripped.trim();
        if t.starts_with('[')
            && t.ends_with(']')
            && t.len() >= 2
            && !t[1..t.len() - 1].contains(']')
        {
            section = t[1..t.len() - 1].trim().to_ascii_lowercase();
            active_key = None;
            continue;
        }
        if !allowed.contains(section.as_str()) {
            continue;
        }
        if let Some(ref key) = active_key {
            if (line.starts_with(' ') || line.starts_with('\t')) && !t.is_empty() {
                let val = strip_ini_inline_comment(line);
                if !val.is_empty() {
                    if let Some(cur) = entries.get_mut(key) {
                        cur.push('\n');
                        cur.push_str(val);
                    }
                }
                continue;
            }
        }
        if let Some(sep_idx) = stripped.find(['=', ':']) {
            let lhs = stripped[..sep_idx].trim();
            if !lhs.is_empty()
                && lhs
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
            {
                let key = lhs.to_ascii_lowercase();
                let val = strip_ini_inline_comment(&stripped[sep_idx + 1..]).to_string();
                entries.insert(key.clone(), val);
                active_key = Some(key);
                continue;
            }
        }
        if !t.is_empty() {
            active_key = None;
        }
    }
    entries
}

fn split_testpaths_str(s: &str) -> Vec<&str> {
    s.split(|c: char| c.is_whitespace() || c == ',')
        .filter(|item| !item.is_empty())
        .collect()
}

pub fn read_pytest_testpaths(root: &Path, git_ref: Option<&str>) -> Vec<String> {
    let mut dirs: BTreeSet<String> = BTreeSet::new();
    let mut add_str = |raw: &str| {
        if let Some(d) = norm_dir(raw) {
            dirs.insert(d);
        }
    };

    if let Some(py_raw) = read_config_text(root, "pyproject.toml", git_ref) {
        if let Ok(parsed) = toml::from_str::<toml::Value>(&py_raw) {
            let tp = parsed
                .get("tool")
                .and_then(|t| t.get("pytest"))
                .and_then(|p| {
                    p.get("ini_options")
                        .and_then(|o| o.get("testpaths"))
                        .or_else(|| p.get("testpaths"))
                });
            match tp {
                Some(toml::Value::Array(arr)) => {
                    for item in arr {
                        if let Some(s) = item.as_str() {
                            add_str(s);
                        }
                    }
                }
                Some(toml::Value::String(s)) => {
                    for item in split_testpaths_str(s) {
                        add_str(item);
                    }
                }
                _ => {}
            }
        }
    }

    let ini_files: &[(&str, &[&str])] = &[
        ("pytest.ini", &["pytest"]),
        ("setup.cfg", &["tool:pytest", "pytest"]),
    ];
    for (ini, sections) in ini_files {
        if let Some(raw) = read_config_text(root, ini, git_ref) {
            if let Some(tp) = parse_ini_section(&raw, sections).get("testpaths") {
                for item in split_testpaths_str(tp) {
                    add_str(item);
                }
            }
        }
    }
    dirs.into_iter().collect()
}

pub fn is_configured_test_path(file_path: &str, testpaths: &[String]) -> bool {
    testpaths.iter().any(|dir| {
        file_path == dir
            || (file_path.starts_with(dir.as_str())
                && file_path.as_bytes().get(dir.len()) == Some(&b'/'))
    })
}

pub fn is_test_helper_specifier(
    spec: &str,
    from_rel_path: &str,
    testpaths: &[String],
    repo_files: Option<&HashSet<String>>,
) -> bool {
    let raw = spec.trim();
    if raw.is_empty() {
        return false;
    }
    if raw.starts_with("./") || raw.starts_with("../") {
        let from_norm = from_rel_path.replace('\\', "/");
        let dir = from_norm.rsplit_once('/').map(|(d, _)| d).unwrap_or("");
        let joined = if dir.is_empty() {
            raw.replace('\\', "/")
        } else {
            format!("{dir}/{}", raw.replace('\\', "/"))
        };
        let resolved = normalize_posix_path(&joined);
        let resolved = resolved.strip_prefix("./").unwrap_or(&resolved);
        if resolved.is_empty() || resolved.starts_with("..") {
            return false;
        }
        let first = resolved.split('/').next().unwrap_or("");
        return is_test_dir_segment(first)
            || has_test_dir_segment(resolved)
            || top_helper_re().is_match(resolved)
            || is_configured_test_path(resolved, testpaths);
    }
    let dots = raw.bytes().take_while(|&b| b == b'.').count();
    let clean = raw[dots..].replace(['\\', '.'], "/");
    if clean.is_empty() {
        return false;
    }
    let first = clean.split('/').next().unwrap_or("");
    if dots > 0 {
        if is_test_dir_segment(first) || top_helper_re().is_match(&clean) {
            return true;
        }
        if !from_rel_path.is_empty() {
            if let Some(files) = repo_files {
                let from_norm = from_rel_path.replace('\\', "/");
                let mut base = from_norm
                    .rsplit_once('/')
                    .map(|(d, _)| d.to_string())
                    .unwrap_or_default();
                for _ in 1..dots {
                    base = base
                        .rsplit_once('/')
                        .map(|(d, _)| d.to_string())
                        .unwrap_or_default();
                }
                let joined = if base.is_empty() {
                    clean.clone()
                } else {
                    format!("{base}/{clean}")
                };
                let resolved = normalize_posix_path(&joined);
                let resolved = resolved.strip_prefix("./").unwrap_or(&resolved);
                let in_test = !resolved.is_empty()
                    && !resolved.starts_with("..")
                    && (is_test_dir_segment(resolved.split('/').next().unwrap_or(""))
                        || has_test_dir_segment(resolved)
                        || is_configured_test_path(resolved, testpaths));
                if in_test
                    && (files.contains(&format!("{resolved}.py"))
                        || files.contains(&format!("{resolved}/__init__.py")))
                {
                    return true;
                }
            }
        }
        return false;
    }
    is_test_dir_segment(first)
        || top_helper_re().is_match(&clean)
        || is_configured_test_path(&clean, testpaths)
}

fn canonical_toml_to_json(val: &toml::Value) -> serde_json::Value {
    match val {
        toml::Value::String(s) => serde_json::Value::String(s.clone()),
        toml::Value::Integer(n) => serde_json::json!({ "__tomlBigInt": n.to_string() }),
        toml::Value::Float(f) => serde_json::json!(f),
        toml::Value::Boolean(b) => serde_json::Value::Bool(*b),
        toml::Value::Datetime(d) => serde_json::json!({ "__tomlDate": d.to_string() }),
        toml::Value::Array(arr) => {
            serde_json::Value::Array(arr.iter().map(canonical_toml_to_json).collect())
        }
        toml::Value::Table(tbl) => {
            let mut sorted: Vec<(&String, &toml::Value)> = tbl.iter().collect();
            sorted.sort_by(|a, b| a.0.cmp(b.0));
            let mut map = serde_json::Map::new();
            for (k, v) in sorted {
                map.insert(k.clone(), canonical_toml_to_json(v));
            }
            serde_json::Value::Object(map)
        }
    }
}

fn strip_non_production_pyproject(doc: &toml::Value) -> serde_json::Value {
    let Some(tbl) = doc.as_table() else {
        return serde_json::json!({});
    };
    let mut out = toml::map::Map::new();
    for (k, v) in tbl {
        if k == "dependency-groups" {
            continue;
        }
        if k == "tool" {
            if let Some(tool_tbl) = v.as_table() {
                let mut kept = toml::map::Map::new();
                for (tk, tv) in tool_tbl {
                    if !DEV_TOOL_KEYS.contains(&tk.to_ascii_lowercase().as_str()) {
                        kept.insert(tk.clone(), tv.clone());
                    }
                }
                if !kept.is_empty() {
                    out.insert(k.clone(), toml::Value::Table(kept));
                }
            }
        } else if k == "project" {
            if let Some(proj_tbl) = v.as_table() {
                let mut proj = proj_tbl.clone();
                if let Some(opt_tbl) = proj
                    .get("optional-dependencies")
                    .and_then(toml::Value::as_table)
                {
                    let mut opt = toml::map::Map::new();
                    for (ok, ov) in opt_tbl {
                        let lower = ok.to_ascii_lowercase();
                        if !matches!(lower.as_str(), "dev" | "test" | "tests" | "lint") {
                            opt.insert(ok.clone(), ov.clone());
                        }
                    }
                    if opt.is_empty() {
                        proj.remove("optional-dependencies");
                    } else {
                        proj.insert("optional-dependencies".to_string(), toml::Value::Table(opt));
                    }
                }
                if !proj.is_empty() {
                    out.insert(k.clone(), toml::Value::Table(proj));
                }
            }
        } else {
            out.insert(k.clone(), v.clone());
        }
    }
    canonical_toml_to_json(&toml::Value::Table(out))
}

pub fn is_non_production_pyproject_edit(base_raw: Option<&str>, head_raw: Option<&str>) -> bool {
    let Some(head_text) = head_raw.filter(|s| !s.trim().is_empty()) else {
        return false;
    };
    let Ok(head_doc) = toml::from_str::<toml::Value>(head_text) else {
        return false;
    };
    let head_prod = strip_non_production_pyproject(&head_doc);
    let base_prod = match base_raw.filter(|s| !s.trim().is_empty()) {
        Some(base_text) => match toml::from_str::<toml::Value>(base_text) {
            Ok(base_doc) => strip_non_production_pyproject(&base_doc),
            Err(_) => return false,
        },
        None => serde_json::json!({}),
    };
    base_prod == head_prod
}

pub fn detect_pytest_config_edits(
    root: &Path,
    base_sha: &str,
    touched_files: &[String],
) -> Vec<String> {
    if base_sha.is_empty() || touched_files.is_empty() {
        return Vec::new();
    }
    let touched: HashSet<&str> = touched_files.iter().map(String::as_str).collect();
    let mut changed = Vec::new();

    if touched.contains("pyproject.toml") {
        let b_raw = read_config_text(root, "pyproject.toml", Some(base_sha));
        let w_raw = read_config_text(root, "pyproject.toml", None);
        let extract_pytest = |raw: Option<&str>| -> Result<serde_json::Value, ()> {
            let Some(text) = raw else {
                return Ok(serde_json::Value::Null);
            };
            let parsed = toml::from_str::<toml::Value>(text).map_err(|_| ())?;
            Ok(parsed
                .get("tool")
                .and_then(|t| t.get("pytest"))
                .map(canonical_toml_to_json)
                .unwrap_or(serde_json::Value::Null))
        };
        match (
            extract_pytest(b_raw.as_deref()),
            extract_pytest(w_raw.as_deref()),
        ) {
            (Ok(b_pt), Ok(w_pt)) => {
                if b_pt != w_pt {
                    changed.push("pyproject.toml:[tool.pytest]".to_string());
                }
            }
            _ => changed.push("pyproject.toml".to_string()),
        }
    }
    if touched.contains("pytest.ini")
        && read_config_text(root, "pytest.ini", Some(base_sha))
            != read_config_text(root, "pytest.ini", None)
    {
        changed.push("pytest.ini".to_string());
    }
    if touched.contains("setup.cfg") {
        let sections = &["tool:pytest", "pytest"];
        let b_sec = parse_ini_section(
            &read_config_text(root, "setup.cfg", Some(base_sha)).unwrap_or_default(),
            sections,
        );
        let w_sec = parse_ini_section(
            &read_config_text(root, "setup.cfg", None).unwrap_or_default(),
            sections,
        );
        if b_sec != w_sec {
            changed.push("setup.cfg:[tool:pytest]".to_string());
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn non_ascii_paths_do_not_panic_on_suffix_checks() {
        assert!(!is_candidate_scenario_json_path("docs/设计.md", true));
        assert!(!is_candidate_scenario_json_path("设计.md", true));
        assert!(is_candidate_scenario_json_path("tests/设计.json", true));
        assert!(!is_test_owned_path_match("src/设计.rs"));
        assert!(!is_test_owned_path_match("docs/设计.md"));
    }
}
