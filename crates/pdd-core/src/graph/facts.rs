// Prompt: prompts/cli/arch-graph.prompt.md

//! Small, pure facts about repository paths and files, shared by the architecture graph
//! (`crate::graph`) and offline lint (`pdd-lint` re-exports them unchanged).

use pdd_infra::path::is_canonical_repo_path;
use regex::Regex;
use serde_json::Value;
use std::collections::HashSet;
use std::sync::OnceLock;

pub fn is_fixture_dir(p: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)fixtures(?:/|$)").expect("re"))
        .is_match(p)
}

pub fn is_contract_doc_path(p: &str) -> bool {
    static RE: OnceLock<Regex> = OnceLock::new();
    RE.get_or_init(|| Regex::new(r"(?i)(?:^|/)contracts/.+\.md$").expect("re"))
        .is_match(p)
        && !p.ends_with(".prompt.md")
}

pub fn scenario_prompt_refs(doc: &Value) -> Vec<String> {
    let Some(obj) = doc.as_object() else {
        return Vec::new();
    };
    let mut seen = HashSet::new();
    let mut refs = Vec::new();
    let mut push = |raw: &str| {
        let clean = raw.strip_prefix("./").unwrap_or(raw);
        if !clean.is_empty() && seen.insert(clean.to_string()) {
            refs.push(clean.to_string());
        }
    };
    if let Some(ep) = obj.get("entry_path").and_then(Value::as_str) {
        push(ep);
    }
    if let Some(arr) = obj.get("entry_paths").and_then(Value::as_array) {
        for p in arr.iter().filter_map(Value::as_str) {
            push(p);
        }
    }
    if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
        for s in steps {
            if let Some(ep) = s.get("entry_path").and_then(Value::as_str) {
                push(ep);
            }
        }
    }
    if let Some(ctx) = obj.get("context").and_then(Value::as_array) {
        for c in ctx {
            if let Some(s) = c.as_str() {
                push(s);
            } else if let Some(co) = c.as_object() {
                if let Some(pp) = co.get("prompt_path").and_then(Value::as_str) {
                    push(pp);
                }
                if let Some(paths) = co.get("paths").and_then(Value::as_array) {
                    for cp in paths.iter().filter_map(Value::as_str) {
                        push(cp);
                    }
                }
            }
        }
    }
    refs
}

#[derive(Debug, Clone)]
pub struct BoundModuleEntry {
    module: String,
    prompt: String,
}

impl BoundModuleEntry {
    pub fn module(&self) -> &str {
        &self.module
    }

    pub fn prompt(&self) -> &str {
        &self.prompt
    }
}

pub fn extract_bound_modules(raw_bindings: Option<&str>) -> Vec<BoundModuleEntry> {
    let Some(raw) = raw_bindings.filter(|s| !s.trim().is_empty()) else {
        return Vec::new();
    };
    let Ok(Value::Object(doc)) = serde_json::from_str::<Value>(raw) else {
        return Vec::new();
    };
    if doc.get("schema_version").and_then(Value::as_str) != Some("pdd.bindings.v1") {
        return Vec::new();
    }
    let Some(modules) = doc.get("modules").and_then(Value::as_array) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item in modules {
        let Some(obj) = item.as_object() else {
            continue;
        };
        let mod_path = obj
            .get("module")
            .and_then(Value::as_str)
            .map(|s| s.strip_prefix("./").unwrap_or(s))
            .unwrap_or("");
        let prompt = obj
            .get("prompt")
            .and_then(Value::as_str)
            .map(|s| s.strip_prefix("./").unwrap_or(s))
            .unwrap_or("");
        if !mod_path.is_empty() && is_canonical_repo_path(mod_path) {
            out.push(BoundModuleEntry {
                module: mod_path.to_string(),
                prompt: if !prompt.is_empty() && is_canonical_repo_path(prompt) {
                    prompt.to_string()
                } else {
                    String::new()
                },
            });
        }
    }
    out
}

pub fn is_lintable_story_path(path: &str) -> bool {
    if !is_canonical_repo_path(path) {
        return false;
    }
    if path.len() < 3 || !path[path.len() - 3..].eq_ignore_ascii_case(".md") {
        return false;
    }
    let parts: Vec<&str> = path.split('/').collect();
    let Some(&base) = parts.last() else {
        return false;
    };
    if base.eq_ignore_ascii_case("plan.md") || base.eq_ignore_ascii_case("readme.md") {
        return false;
    }
    let dirs = &parts[..parts.len() - 1];
    if dirs.contains(&"user_stories") {
        return true;
    }
    dirs.windows(2).any(|w| w[0] == "pdd" && w[1] == "stories")
}
