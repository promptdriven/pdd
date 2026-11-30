// Prompt: prompts/pdd-core/verify-config.prompt.md

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::core::glob::{compile_glob_matcher, matches_glob};
use crate::core::paths::{canonical_repo_path_checked, is_production_surface_file};

pub const MAX_VERIFY_PATHS: usize = 100;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyPathConfig {
    pub id: String,
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub scope: Option<String>,
    pub when: Vec<String>,
    pub run: String,
    pub needs: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyConfig {
    pub configured: bool,
    pub load_status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<String>,
    pub test: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub report: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub formal_command: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mutation_command: Option<String>,
    pub paths: Vec<VerifyPathConfig>,
    pub errors: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MatchedVerifyPath {
    pub id: String,
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub scope: Option<String>,
    pub run: String,
    pub needs: Vec<String>,
    pub matched_files: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyMatchResult {
    pub matched: Vec<MatchedVerifyPath>,
    pub changed_surfaces: Vec<String>,
    pub unmapped_surfaces: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatusVerifyPathView {
    pub id: String,
    pub name: String,
    pub when: Vec<String>,
    pub needs: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StatusVerifyView {
    pub test: Option<String>,
    pub paths: Vec<StatusVerifyPathView>,
    pub matched: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub errors: Option<Vec<String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CapabilityMatchResult {
    pub satisfied: bool,
    pub missing: Vec<String>,
}

fn is_valid_path_id(id: &str) -> bool {
    let bytes = id.as_bytes();
    if bytes.is_empty() || bytes.len() > 64 {
        return false;
    }
    if !bytes[0].is_ascii_alphanumeric() {
        return false;
    }
    bytes[1..]
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || matches!(*b, b'.' | b'_' | b'-'))
}

fn parse_optional_nonblank_string(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    errors: &mut Vec<String>,
) -> Option<String> {
    match obj.get(key) {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => {
            let trimmed = s.trim();
            if trimmed.is_empty() {
                errors.push(format!("verify.{key} must be a non-blank string"));
                None
            } else {
                Some(trimmed.to_string())
            }
        }
        Some(_) => {
            errors.push(format!("verify.{key} must be a string"));
            None
        }
    }
}

pub fn parse_verify_config(raw_json: Option<&str>, source_path: &str) -> VerifyConfig {
    let Some(raw) = raw_json else {
        return VerifyConfig {
            configured: false,
            load_status: "absent".to_string(),
            source: None,
            test: None,
            report: None,
            formal_command: None,
            mutation_command: None,
            paths: Vec::new(),
            errors: Vec::new(),
        };
    };

    let parsed: Value = match serde_json::from_str(raw) {
        Ok(v) => v,
        Err(e) => {
            return VerifyConfig {
                configured: false,
                load_status: "invalid".to_string(),
                source: Some(source_path.to_string()),
                test: None,
                report: None,
                formal_command: None,
                mutation_command: None,
                paths: Vec::new(),
                errors: vec![format!("{source_path}: invalid JSON ({e})")],
            };
        }
    };

    let Some(root_obj) = parsed.as_object() else {
        return VerifyConfig {
            configured: false,
            load_status: "invalid".to_string(),
            source: Some(source_path.to_string()),
            test: None,
            report: None,
            formal_command: None,
            mutation_command: None,
            paths: Vec::new(),
            errors: vec![format!("{source_path}: root must be a JSON object")],
        };
    };

    let verify_val = match root_obj.get("verify") {
        None | Some(Value::Null) => {
            return VerifyConfig {
                configured: false,
                load_status: "ok".to_string(),
                source: Some(source_path.to_string()),
                test: None,
                report: None,
                formal_command: None,
                mutation_command: None,
                paths: Vec::new(),
                errors: Vec::new(),
            };
        }
        Some(v) => v,
    };

    let Some(verify_obj) = verify_val.as_object() else {
        return VerifyConfig {
            configured: false,
            load_status: "invalid".to_string(),
            source: Some(source_path.to_string()),
            test: None,
            report: None,
            formal_command: None,
            mutation_command: None,
            paths: Vec::new(),
            errors: vec![format!("{source_path}: verify must be a JSON object")],
        };
    };

    let mut errors = Vec::new();
    let test = parse_optional_nonblank_string(verify_obj, "test", &mut errors);
    let formal_command = parse_optional_nonblank_string(verify_obj, "formal_command", &mut errors);
    let mutation_command =
        parse_optional_nonblank_string(verify_obj, "mutation_command", &mut errors);

    let report = match verify_obj.get("report") {
        None | Some(Value::Null) => None,
        Some(Value::String(s)) => match canonical_repo_path_checked(s) {
            Ok(p) => Some(p),
            Err(e) => {
                errors.push(format!(
                    "verify.report is not a canonical repo path ({})",
                    e.code()
                ));
                None
            }
        },
        Some(_) => {
            errors.push("verify.report must be a canonical repo path string".to_string());
            None
        }
    };

    let mut paths = Vec::new();
    if let Some(paths_val) = verify_obj.get("paths") {
        if !paths_val.is_null() {
            match paths_val.as_array() {
                None => errors.push("verify.paths must be an array".to_string()),
                Some(arr) => {
                    if arr.len() > MAX_VERIFY_PATHS {
                        errors.push(format!(
                            "verify.paths exceeds maximum of {MAX_VERIFY_PATHS} entries"
                        ));
                    }
                    let mut seen_ids = BTreeSet::new();
                    for (idx, item) in arr.iter().take(MAX_VERIFY_PATHS).enumerate() {
                        let Some(entry) = item.as_object() else {
                            errors.push(format!("verify.paths[{idx}] must be an object"));
                            continue;
                        };
                        let id = match entry.get("id").and_then(Value::as_str) {
                            Some(s) if is_valid_path_id(s) => {
                                if !seen_ids.insert(s.to_string()) {
                                    errors
                                        .push(format!("verify.paths[{idx}]: duplicate id \"{s}\""));
                                }
                                Some(s.to_string())
                            }
                            _ => {
                                errors.push(format!(
                                    "verify.paths[{idx}].id must match ^[A-Za-z0-9][A-Za-z0-9._-]{{0,63}}$"
                                ));
                                None
                            }
                        };

                        let name = match entry.get("name") {
                            None | Some(Value::Null) => id.clone().unwrap_or_default(),
                            Some(Value::String(s)) => {
                                let t = s.trim();
                                if t.is_empty() {
                                    id.clone().unwrap_or_default()
                                } else {
                                    t.to_string()
                                }
                            }
                            Some(_) => {
                                errors.push(format!("verify.paths[{idx}].name must be a string"));
                                id.clone().unwrap_or_default()
                            }
                        };

                        let scope = match entry.get("scope") {
                            None | Some(Value::Null) => None,
                            Some(Value::String(s))
                                if matches!(
                                    s.as_str(),
                                    "integration" | "cross-part" | "journey" | "e2e"
                                ) =>
                            {
                                Some(s.clone())
                            }
                            Some(_) => {
                                errors.push(format!(
                                    "verify.paths[{idx}].scope must be integration, cross-part, journey, or e2e"
                                ));
                                None
                            }
                        };

                        let mut when_list = Vec::new();
                        match entry.get("when").and_then(Value::as_array) {
                            Some(w_arr) if !w_arr.is_empty() => {
                                for (wi, wv) in w_arr.iter().enumerate() {
                                    match wv.as_str() {
                                        Some(pat) => match compile_glob_matcher(pat) {
                                            Ok(_) => when_list.push(pat.to_string()),
                                            Err(e) => errors.push(format!(
                                                "verify.paths[{idx}].when[{wi}] invalid glob \"{pat}\" ({})",
                                                e.code()
                                            )),
                                        },
                                        None => errors.push(format!(
                                            "verify.paths[{idx}].when[{wi}] must be a string"
                                        )),
                                    }
                                }
                            }
                            _ => errors.push(format!(
                                "verify.paths[{idx}].when must be a non-empty array of globs"
                            )),
                        }

                        let run = match entry.get("run").and_then(Value::as_str) {
                            Some(s) if !s.trim().is_empty() => Some(s.trim().to_string()),
                            _ => {
                                errors.push(format!(
                                    "verify.paths[{idx}].run must be a non-blank string"
                                ));
                                None
                            }
                        };

                        let mut needs = Vec::new();
                        if let Some(n_val) = entry.get("needs") {
                            if !n_val.is_null() {
                                match n_val.as_array() {
                                    Some(n_arr) => {
                                        for (ni, nv) in n_arr.iter().enumerate() {
                                            match nv.as_str() {
                                                Some(s) if !s.trim().is_empty() => {
                                                    needs.push(s.trim().to_string())
                                                }
                                                _ => errors.push(format!(
                                                    "verify.paths[{idx}].needs[{ni}] must be a non-blank string"
                                                )),
                                            }
                                        }
                                    }
                                    None => errors.push(format!(
                                        "verify.paths[{idx}].needs must be an array"
                                    )),
                                }
                            }
                        }

                        if let (Some(id), Some(run)) = (id, run) {
                            if !when_list.is_empty() {
                                paths.push(VerifyPathConfig {
                                    id,
                                    name,
                                    scope,
                                    when: when_list,
                                    run,
                                    needs,
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    let load_status = if errors.is_empty() {
        "ok".to_string()
    } else {
        "invalid".to_string()
    };
    let configured = test.is_some()
        || formal_command.is_some()
        || mutation_command.is_some()
        || report.is_some()
        || !paths.is_empty();

    VerifyConfig {
        configured,
        load_status,
        source: Some(source_path.to_string()),
        test,
        report,
        formal_command,
        mutation_command,
        paths,
        errors,
    }
}

pub fn match_verify_paths(config: &VerifyConfig, touched_files: &[String]) -> VerifyMatchResult {
    let mut touched_set = BTreeSet::new();
    for f in touched_files {
        if canonical_repo_path_checked(f).is_ok() {
            touched_set.insert(f.clone());
        }
    }
    let changed_surfaces: Vec<String> = touched_set
        .iter()
        .filter(|f| is_production_surface_file(f))
        .cloned()
        .collect();

    let mut matched = Vec::new();
    let mut covered_surfaces = BTreeSet::new();

    for entry in &config.paths {
        let mut entry_matched_files = Vec::new();
        for f in &touched_set {
            let hit = entry.when.iter().any(|pat| {
                let res = matches_glob(pat, f);
                res.ok && res.matched
            });
            if hit {
                entry_matched_files.push(f.clone());
                if is_production_surface_file(f) {
                    covered_surfaces.insert(f.clone());
                }
            }
        }
        if !entry_matched_files.is_empty() {
            matched.push(MatchedVerifyPath {
                id: entry.id.clone(),
                name: entry.name.clone(),
                scope: entry.scope.clone(),
                run: entry.run.clone(),
                needs: entry.needs.clone(),
                matched_files: entry_matched_files,
            });
        }
    }

    let unmapped_surfaces: Vec<String> = changed_surfaces
        .iter()
        .filter(|s| !covered_surfaces.contains(*s))
        .cloned()
        .collect();

    VerifyMatchResult {
        matched,
        changed_surfaces,
        unmapped_surfaces,
    }
}

pub fn project_status_verify(config: &VerifyConfig, matched_ids: &[String]) -> StatusVerifyView {
    let paths = config
        .paths
        .iter()
        .map(|p| StatusVerifyPathView {
            id: p.id.clone(),
            name: p.name.clone(),
            when: p.when.clone(),
            needs: p.needs.clone(),
        })
        .collect();
    let errors = if config.errors.is_empty() {
        None
    } else {
        Some(config.errors.clone())
    };
    StatusVerifyView {
        test: config.test.clone(),
        paths,
        matched: matched_ids.to_vec(),
        errors,
    }
}

pub fn match_capabilities(
    needs: &[String],
    probed: &BTreeMap<String, bool>,
    env_capabilities: Option<&str>,
    overrides: &BTreeMap<String, bool>,
) -> CapabilityMatchResult {
    let mut effective = probed.clone();
    if let Some(env_str) = env_capabilities {
        for raw_tok in env_str.split(',') {
            let tok = raw_tok.trim();
            if tok.is_empty() {
                continue;
            }
            if let Some(rest) = tok.strip_prefix('!') {
                let name = rest.trim();
                if !name.is_empty() {
                    effective.insert(name.to_string(), false);
                }
            } else {
                effective.insert(tok.to_string(), true);
            }
        }
    }
    for (k, v) in overrides {
        effective.insert(k.clone(), *v);
    }

    let mut missing_set = BTreeSet::new();
    for need in needs {
        if !effective.get(need).copied().unwrap_or(false) {
            missing_set.insert(need.clone());
        }
    }
    let missing: Vec<String> = missing_set.into_iter().collect();
    CapabilityMatchResult {
        satisfied: missing.is_empty(),
        missing,
    }
}

pub fn detect_repo_test_command(
    root_entries: &[String],
    has_src_dir: bool,
    package_json: Option<&str>,
) -> Option<String> {
    let has = |name: &str| root_entries.iter().any(|e| e == name);

    if let Some(pkg_raw) = package_json {
        if let Ok(Value::Object(pkg)) = serde_json::from_str::<Value>(pkg_raw) {
            if let Some(test_script) = pkg
                .get("scripts")
                .and_then(Value::as_object)
                .and_then(|s| s.get("test"))
                .and_then(Value::as_str)
            {
                let trimmed = test_script.trim();
                if !trimmed.is_empty()
                    && !trimmed.to_ascii_lowercase().contains("no test specified")
                {
                    if has("pnpm-lock.yaml") {
                        return Some("pnpm test".to_string());
                    }
                    if has("yarn.lock") {
                        return Some("yarn test".to_string());
                    }
                    return Some("npm test".to_string());
                }
            }
            let has_vitest = pkg
                .get("dependencies")
                .and_then(Value::as_object)
                .is_some_and(|d| d.contains_key("vitest"))
                || pkg
                    .get("devDependencies")
                    .and_then(Value::as_object)
                    .is_some_and(|d| d.contains_key("vitest"));
            if has_vitest {
                return Some("npx vitest run".to_string());
            }
        }
    }

    if has("go.mod") {
        return Some("go test ./...".to_string());
    }
    if has("Cargo.toml") {
        return Some("cargo test".to_string());
    }
    if has("pyproject.toml") || has("pytest.ini") || has("setup.cfg") {
        if has_src_dir {
            return Some("PYTHONPATH=src pytest".to_string());
        }
        return Some("pytest".to_string());
    }
    None
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LoadedVerifyConfigPort {
    pub test: Option<String>,
    pub paths: Vec<VerifyPathConfig>,
    pub errors: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub formal_command: Option<String>,
}
