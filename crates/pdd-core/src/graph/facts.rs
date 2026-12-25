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

fn collect_json_seed_refs_inner(val: &Value, seen: &mut HashSet<String>, out: &mut Vec<String>) {
    match val {
        Value::Object(map) => {
            if let Some(raw) = map.get("$seed").and_then(Value::as_str) {
                let trimmed = raw.trim();
                if !trimmed.is_empty() && seen.insert(trimmed.to_string()) {
                    out.push(trimmed.to_string());
                }
            }
            for (k, v) in map {
                if k != "$seed" {
                    collect_json_seed_refs_inner(v, seen, out);
                }
            }
        }
        Value::Array(arr) => {
            for item in arr {
                collect_json_seed_refs_inner(item, seen, out);
            }
        }
        _ => {}
    }
}

/// Recursively collect every `$seed` file reference anywhere inside an arbitrary JSON value
/// (used when tracing nested `$seed` links inside external seed files).
pub fn json_seed_refs(val: &Value) -> Vec<String> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    collect_json_seed_refs_inner(val, &mut seen, &mut out);
    out
}

/// Extract external `$seed` file references from `seeds`, `initial_world`, and step inputs.
/// Preserves clean repo-relative or scenario-relative paths (caller resolves relative to repo root
/// or scenario directory).
pub fn scenario_seed_refs(doc: &Value) -> Vec<String> {
    fn visit(val: &Value, seen: &mut HashSet<String>, out: &mut Vec<String>) {
        match val {
            Value::Object(map) => {
                if let Some(raw) = map.get("$seed").and_then(Value::as_str) {
                    let clean = raw.trim().strip_prefix("./").unwrap_or(raw.trim());
                    if !clean.is_empty()
                        && !clean.starts_with('/')
                        && !clean.starts_with('~')
                        && !clean.contains('\\')
                        && !clean.contains('#')
                        && clean.ends_with(".json")
                        && seen.insert(clean.to_string())
                    {
                        out.push(clean.to_string());
                    }
                }
                for (k, v) in map {
                    if k != "$seed" {
                        visit(v, seen, out);
                    }
                }
            }
            Value::Array(arr) => {
                for item in arr {
                    visit(item, seen, out);
                }
            }
            _ => {}
        }
    }
    let Some(obj) = doc.as_object() else {
        return Vec::new();
    };
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    if let Some(seeds) = obj.get("seeds") {
        visit(seeds, &mut seen, &mut out);
    }
    if let Some(iw) = obj.get("initial_world") {
        visit(iw, &mut seen, &mut out);
    }
    for top_key in ["patch", "set"] {
        if let Some(v) = obj.get(top_key) {
            visit(v, &mut seen, &mut out);
        }
    }
    if let Some(steps) = obj.get("steps").and_then(Value::as_array) {
        for s in steps {
            for field in ["input", "patch", "set"] {
                if let Some(v) = s.get(field) {
                    visit(v, &mut seen, &mut out);
                }
            }
        }
    }
    out
}

pub fn is_lintable_story_path(path: &str) -> bool {
    if !is_canonical_repo_path(path) {
        return false;
    }
    if !pdd_infra::path::ends_with_ascii_ci(path, ".md") {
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
